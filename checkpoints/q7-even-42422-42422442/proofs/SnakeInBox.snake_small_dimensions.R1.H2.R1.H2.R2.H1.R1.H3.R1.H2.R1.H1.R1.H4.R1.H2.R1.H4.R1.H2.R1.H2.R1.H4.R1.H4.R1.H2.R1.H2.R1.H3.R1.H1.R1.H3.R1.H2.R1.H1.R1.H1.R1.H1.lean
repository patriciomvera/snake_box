import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s18674 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 105565196386356) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 135801968418967) (lf 9076689904751377694788) (lf 135801968418967) (lf 135801968418967)) (lf 16980386013) (lf 1720444884563640414)) (node (node (lf 909820592747806859) (lf 127552476479496) (lf 909820592747806859) (lf 909820592747806859)) (lf 17114325167) (lf 6912794663) (lf 3408225)) (node (node (lf 1564823) (lf 118756785979406) (lf 1564823) (lf 1564823)) (lf 128106595147913) (lf 132507057823949) (lf 136350985551916)) (node (node (lf 15772016811) (lf 1343524) (lf 15772016811) (lf 15772016811)) (lf 14430134419) (lf 139104933028069) (lf 7527055294175667142684))) (node (node (node (lf 4630814725) (lf 112163071557696) (lf 4630814725) (lf 4630814725)) (node (lf 136352328237224) (lf 8560226107782356140102) (lf 136352328237224) (lf 136352328237224)) (lf 1843297) (lf 3244301)) (node (node (lf 1171471) (lf 8707754990291166740488) (lf 1171471) (lf 1171471)) (lf 112713432342661) (lf 66528037642281) (lf 3277173)) (node (node (lf 125906229502117) (lf 129752305074196) (lf 125906229502117) (lf 125906229502117)) (lf 15772262603) (lf 69826572574767) (lf 138550545711156)) (node (node (lf 1433647) (lf 130853024677926) (lf 1433647) (lf 1433647)) (lf 135804250415303) (lf 136905775538391) (lf 9372062967922403770396))) (node (node (node (lf 4764852231) (lf 136353804124246) (lf 4764852231) (lf 4764852231)) (node (lf 4362575901) (lf 8707908152260916215888) (lf 4362575901) (lf 4362575901)) (lf 1990885) (lf 3227943)) (node (node (lf 3557007381) (lf 129751499767816) (lf 3557007381) (lf 3557007381)) (lf 1035945575462789254) (lf 136905372803241) (lf 3408255)) (node (node (lf 127005338443943) (lf 8707908119275567382548) (lf 127005338443943) (lf 127005338443943)) (lf 121509793800333) (lf 62129856946281) (lf 139650862661696)) (node (node (lf 16308936883) (lf 127554489745446) (lf 16308936883) (lf 16308936883)) (lf 5973401673) (lf 9372063017957968363702) (lf 7527055302971760164908))) (node (node (node (lf 4899020805) (lf 8559955857719852957704) (lf 4899020805) (lf 4899020805)) (node (lf 9298023808193998979228) (lf 9003074085033454960744) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16443580645) (lf 3547567)) (node (node (lf 963870385950048390) (lf 90169349013516) (lf 963870385950048390) (lf 963870385950048390)) (lf 57730333745221) (lf 1941613) (lf 95668786282536)) (node (node (lf 11342766245) (lf 7674737329858134196246) (lf 11342766245) (lf 11342766245)) (lf 6510223433) (lf 1990771) (lf 2080894)) (node (node (lf 16443154597) (lf 1704016) (lf 16443154597) (lf 16443154597)) (lf 1558297154291384394) (lf 16712130777) (lf 9372062976718496792620)))) (node (node (node (node (lf 1138823) (lf 9371864822732938641460) (lf 1138823) (lf 1138823)) (node (lf 12282405033) (lf 8707800059272789360708) (lf 12282405033) (lf 12282405033)) (lf 16980353181) (lf 140204243140798)) (node (node (lf 42334217805837) (lf 1114120) (lf 42334217805837) (lf 42334217805837)) (lf 175926223028284) (lf 15638257831) (lf 3539297)) (node (node (lf 1581213) (lf 90169885884436) (lf 1581213) (lf 1581213)) (lf 119310502109321) (lf 132507057627309) (lf 100067235512366)) (node (node (lf 11068532865973856059404) (lf 8560181053094384680996) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 65426915254343) (lf 1135043461982863588) (lf 9371765730346996776988))) (node (node (node (lf 13221568645) (lf 9150548936441364922432) (lf 13221568645) (lf 13221568645)) (node (lf 516147) (lf 8560262136579375169606) (lf 516147) (lf 516147)) (lf 1585320401457348688) (lf 3391773)) (node (node (lf 11745222791) (lf 8707800026287440527368) (lf 11745222791) (lf 11745222791)) (lf 125357748953220) (lf 108807751456828358694338600) (lf 3424633)) (node (node (lf 1026915284316102788) (lf 7674728321559367811092) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 44535388872717) (lf 132507192090799) (lf 112162400469046)) (node (node (lf 131403384971407) (lf 7674728331454972461094) (lf 131403384971407) (lf 131403384971407)) (lf 118211661586583) (lf 140204444672183) (lf 7527091329569755938856))) (node (node (node (lf 9597689991) (lf 139654620758136) (lf 9597689991) (lf 9597689991)) (node (lf 4094009373) (lf 129756331606096) (lf 4094009373) (lf 4094009373)) (lf 133056612319460) (lf 3359023)) (node (node (lf 98966516703378) (lf 5460875833932270125068) (lf 98966516703378) (lf 98966516703378)) (lf 48933166964805) (lf 9150666052579048063144) (lf 94568469331996)) (node (node (lf 127005875364007) (lf 7305649325995941199894) (lf 127005875364007) (lf 127005875364007)) (lf 8707800064226900869260) (lf 1657386792662171728) (lf 136352864600136)) (node (node (lf 1089971177462849682) (lf 127556503011396) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 8120901705) (lf 9372058511608756486326) (lf 9371756731943835041836))) (node (node (node (lf 110512261111941) (lf 7674521149379438624776) (lf 110512261111941) (lf 110512261111941)) (lf 8523358271) (lf 15906676933) (lf 3342661)) (node (node (lf 5972860937) (lf 118756651761676) (lf 5972860937) (lf 5972860937)) (lf 48933703852041) (lf 68727060930605) (lf 1376296)) (node (node (lf 128104447402121) (lf 8707836062781040951318) (lf 128104447402121) (lf 128104447402121)) (lf 62128917192781) (lf 16443662515) (lf 136355548954736)) (node (node (lf 65424633159703) (lf 1769560) (lf 65424633159703) (lf 65424633159703)) (lf 1827027) (lf 16712016089) (lf 9297978763947629002798)))) (node (node (node (node (lf 1089541) (lf 9150449851752004452406) (lf 1089541) (lf 1089541)) (node (lf 16711606441) (lf 8560262135479863541828) (lf 16711606441) (lf 16711606441)) (lf 8523604055) (lf 3219847)) (node (node (lf 112711552835723) (lf 8560172030501967134728) (lf 112711552835723) (lf 112711552835723)) (lf 21475369020) (lf 16577781959) (lf 3211625)) (node (node (lf 29140078370853) (lf 7305658332095684329492) (lf 29140078370853) (lf 29140078370853)) (lf 128107668906121) (lf 139104127393965) (lf 138550143057966)) (node (node (lf 130304812884133) (lf 9002983975657512042532) (lf 130304812884133) (lf 130304812884133)) (lf 65426780905495) (lf 1135043461982748852) (lf 109961632350236))) (node (node (node (lf 11074183301) (lf 9372026963314640552008) (lf 11074183301) (lf 11074183301)) (node (lf 1548459) (lf 9076843028238220197958) (lf 1548459) (lf 1548459)) (lf 15101305049) (lf 3522845)) (node (node (lf 14161191059) (lf 8560262102494514708488) (lf 14161191059) (lf 14161191059)) (lf 12027736550504451858438) (lf 136904835915977) (lf 3219847)) (node (node (lf 56628540203047) (lf 7674737328758622568468) (lf 56628540203047) (lf 56628540203047)) (lf 114912724082885) (lf 140203773485231) (lf 138550679928886)) (node (node (lf 1071961176664260774) (lf 7969885243834116915238) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 8191327264458147414166) (lf 140204310421719) (lf 117659019165736))) (node (node (node (lf 11208351879) (lf 5460866824533992112136) (lf 11208351879) (lf 11208351879)) (node (lf 12953559213) (lf 8707908156658962727000) (lf 12953559213) (lf 12953559213)) (lf 7047258181) (lf 3424567)) (node (node (lf 3691175955) (lf 7231790286609372577804) (lf 3691175955) (lf 3691175955)) (lf 57729796874311) (lf 9150666052578913616040) (lf 105563585773596)) (node (node (lf 1035923583082487942) (lf 108861718052886) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 7449747527) (lf 132507192074449) (lf 136353133035596)) (node (node (lf 12148170917) (lf 127556637229126) (lf 12148170917) (lf 12148170917)) (lf 136903762043081) (lf 66528306077785) (lf 105564659515436))) (node (node (node (lf 109962438189190) (lf 8707601867903835865096) (lf 109962438189190) (lf 109962438189190)) (lf 12953575607) (lf 15369543845) (lf 3457357)) (node (node (lf 1279072875734867988) (lf 108861046964236) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 119310502125765) (lf 110016382146554406048989228) (lf 95669054717996)) (node (node (lf 15637749897) (lf 91270471270436) (lf 15637749897) (lf 15637749897)) (lf 132506252353737) (lf 1108019665060905138) (lf 139654620758136)) (node (node (lf 12282388647) (lf 1933420) (lf 12282388647) (lf 12282388647)) (lf 1810525) (lf 1711436585662906428) (lf 9371846805035894243374)))) (node (node (node (node (lf 2483134469) (lf 136351656640566) (lf 2483134469) (lf 2483134469)) (node (lf 16711688361) (lf 9076843027138708570180) (lf 16711688361) (lf 16711688361)) (lf 1843423) (lf 3514795)) (node (node (lf 112711552966797) (lf 107761266884616) (lf 112711552966797) (lf 112711552966797)) (lf 11953940561512800755716) (lf 1908841) (lf 3285391)) (node (node (lf 95119098552453) (lf 108861583835156) (lf 95119098552453) (lf 95119098552453)) (lf 8560262138234951729288) (lf 9298226494919463764140) (lf 1474612)) (node (node (lf 1062944631225090188) (lf 108862791794726) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 135804250415315) (lf 66528440148023) (lf 136349911810076))) (node (node (node (lf 1105927) (lf 131955086458956) (lf 1105927) (lf 1105927)) (node (lf 104466222563498) (lf 135253218738246) (lf 104466222563498) (lf 104466222563498)) (lf 843877) (lf 3309861)) (node (node (lf 945853788350218387) (lf 9003056017858387312648) (lf 945853788350218387) (lf 945853788350218387)) (lf 127008023044231) (lf 136904835899593) (lf 3506557)) (node (node (lf 10847144912192706764806) (lf 114359142055956) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 130306155323589) (lf 1144046262788374702) (lf 123158187999296)) (node (node (lf 8781505959233624260750) (lf 8560262118987189125158) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9076798001593970114710) (lf 140204310323383) (lf 138549740404776))) (node (node (node (lf 13356032135) (lf 7231790284410349322248) (lf 13356032135) (lf 13356032135)) (node (lf 16980091061) (lf 129756868477016) (lf 16980091061) (lf 16980091061)) (lf 7315693605) (lf 3408193)) (node (node (lf 118209782145171) (lf 8707529812508821061644) (lf 118209782145171) (lf 118209782145171)) (lf 57729259986953) (lf 16040943819) (lf 131951865233436)) (node (node (lf 22542605918217) (lf 1228822) (lf 22542605918217) (lf 22542605918217)) (lf 1712209) (lf 1085498367919587536) (lf 1835104)) (node (node (lf 12685058213) (lf 118761215164496) (lf 12685058213) (lf 12685058213)) (lf 136354006221000) (lf 1693419988130267224) (lf 136350985551916))) (node (node (node (lf 13624254603) (lf 107761266884616) (lf 13624254603) (lf 13624254603)) (lf 12819292335) (lf 7047274567) (lf 3277145)) (node (node (lf 14832345237) (lf 8707908114877520871436) (lf 14832345237) (lf 14832345237)) (lf 128107132035271) (lf 139104127639757) (lf 109962706092076)) (node (node (lf 11745468587) (lf 108862657576996) (lf 11745468587) (lf 11745468587)) (lf 131956429430984) (lf 13724918087124272316468) (lf 6420241642551826022428)) (node (node (lf 16577454263) (lf 2015350) (lf 16577454263) (lf 16577454263)) (lf 8389369933) (lf 139104597409980) (lf 9372080992216517935150))))) (node (node (node (node (node (lf 1106053) (lf 9298023803242437673012) (lf 1106053) (lf 1106053)) (node (lf 135801968320663) (lf 108864805060676) (lf 135801968320663) (lf 135801968320663)) (lf 15101304989) (lf 1720444884563509310)) (node (node (lf 1155085) (lf 129751499767816) (lf 1155085) (lf 1155085)) (lf 2089151) (lf 16040927463) (lf 3440993)) (node (node (lf 1564815) (lf 135249460641806) (lf 1564815) (lf 1564815)) (lf 119311039013061) (lf 132507057823917) (lf 138550008840236)) (node (node (lf 1053937981860438154) (lf 7305793448880598712356) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 16309182611) (lf 139104933028021) (lf 9371729701549977747484))) (node (node (node (lf 9463472261) (lf 9371864829330008408128) (lf 9463472261) (lf 9463472261)) (node (lf 136352328220840) (lf 8707800060372300988486) (lf 136352328220840) (lf 136352328220840)) (lf 12986944728738600517712) (lf 3211535)) (node (node (lf 3154239495) (lf 108860778528776) (lf 3154239495) (lf 3154239495)) (lf 125358017413317) (lf 108807751488355205487820872) (lf 3252619)) (node (node (lf 125906229436549) (lf 130851816718356) (lf 125906229436549) (lf 125906229436549)) (lf 13758980235) (lf 7584210991) (lf 139650057355316)) (node (node (lf 61026049777679) (lf 134151559610406) (lf 61026049777679) (lf 61026049777679)) (lf 119311441649815) (lf 136905775538359) (lf 94569274638376))) (node (node (node (lf 2617434119) (lf 136355548954736) (lf 2617434119) (lf 2617434119)) (node (lf 8389140541) (lf 9003056057440805912656) (lf 8389140541) (lf 8389140541)) (lf 1925351) (lf 3260711)) (node (node (lf 99516339626131) (lf 130851011411976) (lf 99516339626131) (lf 99516339626131)) (lf 126458200121478) (lf 132506789159081) (lf 3441023)) (node (node (lf 100616656707719) (lf 127553281785876) (lf 100616656707719) (lf 100616656707719)) (lf 130305886822541) (lf 62129856946257) (lf 112163608428616)) (node (node (lf 12282388627) (lf 108864805060676) (lf 12282388627) (lf 12282388627)) (lf 8120901719) (lf 9372063017957968232630) (lf 9150368781461153497132))) (node (node (node (lf 4899282953) (lf 8707529810309797806088) (lf 4899282953) (lf 4899282953)) (node (lf 1564735) (lf 135255500439656) (lf 1564735) (lf 1564735)) (lf 15638241477) (lf 3178821)) (node (node (lf 1543675913) (lf 7305658327697637818380) (lf 1543675913) (lf 1543675913)) (lf 48933166948361) (lf 68727060930667) (lf 100066832859176)) (node (node (lf 128104447402149) (lf 8560181045397803286550) (lf 128104447402149) (lf 128104447402149)) (lf 7583965257) (lf 7986913395) (lf 131956428636256)) (node (node (lf 16443154581) (lf 127557845188696) (lf 16443154581) (lf 16443154581)) (lf 1827037) (lf 136905641238745) (lf 9297969756748374245422)))) (node (node (node (node (lf 1204359) (lf 131953475846196) (lf 1204359) (lf 1204359)) (node (lf 16711606453) (lf 9002947964452679057476) (lf 16711606453) (lf 16711606453)) (lf 6510338135) (lf 140203706269886)) (node (node (lf 9887797121270128132100) (lf 7305793433487435923464) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 175926223028284) (lf 16577847527) (lf 3260771)) (node (node (lf 1843357) (lf 7969732111551181389844) (lf 1843357) (lf 1843357)) (lf 128106595131529) (lf 139104127590605) (lf 105564793733166)) (node (node (lf 95119232770189) (lf 108862657576996) (lf 95119232770189) (lf 95119232770189)) (lf 48934106488855) (lf 1135043461982863540) (lf 7379562406379015110684))) (node (node (node (lf 10000375941) (lf 9372062987713613070400) (lf 10000375941) (lf 10000375941)) (node (lf 1414164371881738282) (lf 118760544075846) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1585320401457315920) (lf 3440925)) (node (node (lf 95667109314694) (lf 9002947931467330224136) (lf 95667109314694) (lf 95667109314694)) (lf 125358017388676) (lf 108807751488355205487591464) (lf 3449251)) (node (node (lf 1026919682362613892) (lf 7969876226739257507860) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 59928820162573) (lf 140203907735783) (lf 1490998)) (node (node (lf 131403384938639) (lf 8560172046994641551398) (lf 131403384938639) (lf 131403384938639)) (lf 135804653068487) (lf 136905775440087) (lf 100066832859176))) (node (node (node (lf 10134560903) (lf 139654889193596) (lf 10134560903) (lf 10134560903)) (node (lf 8389107757) (lf 130855843250256) (lf 8389107757) (lf 8389107757)) (lf 1876069) (lf 3424565)) (node (node (lf 98966046916740) (lf 5534689831825006821388) (lf 98966046916740) (lf 98966046916740)) (lf 57729259987013) (lf 8855486620552901755048) (lf 95667980976156)) (node (node (lf 127005875298439) (lf 7231871356900223533078) (lf 127005875298439) (lf 127005875298439)) (lf 8707854109071898132620) (lf 1657386792662138960) (lf 139651399532616)) (node (node (lf 1482805) (lf 1605700) (lf 1482805) (lf 1482805)) (lf 12691900407449987498056) (lf 2039929) (lf 100067101294636))) (node (node (node (lf 92368171745412) (lf 8559964864919107715080) (lf 92368171745412) (lf 92368171745412)) (lf 4228309039) (lf 15906676901) (lf 3162439)) (node (node (lf 153937533648916) (lf 1146892) (lf 153937533648916) (lf 153937533648916)) (lf 57729796874249) (lf 62129722466349) (lf 131952670539816)) (node (node (lf 11342749833) (lf 118757322850326) (lf 11342749833) (lf 11342749833)) (lf 123709085556937) (lf 16577880275) (lf 138554572243056)) (node (node (lf 11437512784544503578646) (lf 129757942218856) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1827019) (lf 1121531563521933528) (lf 9371765740242601426990)))) (node (node (node (node (lf 872488965) (lf 9371810780636921724982) (lf 872488965) (lf 872488965)) (node (lf 12953493673) (lf 8707836088069808390212) (lf 12953493673) (lf 12953493673)) (lf 1040479) (lf 3293443)) (node (node (lf 95118293049477) (lf 8707745983091911983112) (lf 95118293049477) (lf 95118293049477)) (lf 1581247) (lf 16577781927) (lf 3260777)) (node (node (lf 10773348923201055662084) (lf 8560036929110215540756) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 8560262142083443769540) (lf 9298240007368016167116) (lf 139649654702126)) (node (node (lf 130303739076749) (lf 118758262374436) (lf 130303739076749) (lf 130303739076749)) (lf 103367511432038939215151126) (lf 2023543) (lf 112160655638556))) (node (node (node (lf 13221666949) (lf 9372062992111659581512) (lf 13221666949) (lf 13221666949)) (node (lf 1564851) (lf 127556637229126) (lf 1564851) (lf 1564851)) (lf 15101305041) (lf 3178789)) (node (node (lf 12013723795) (lf 8707836055084459556872) (lf 12013723795) (lf 12013723795)) (lf 127008023060679) (lf 128108608430249) (lf 3391869)) (node (node (lf 10846928735012546469894) (lf 7969885233938512265236) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 130306155323595) (lf 140203773452463) (lf 139650191573046)) (node (node (lf 1071952929991475342) (lf 108862791794726) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 9076798002144061571222) (lf 140204310421687) (lf 123156577386536))) (node (node (node (lf 13355835527) (lf 5534653800828964536328) (lf 13355835527) (lf 13355835527)) (node (lf 16980123837) (lf 127557845188696) (lf 16980123837) (lf 16980123837)) (lf 7047258149) (lf 3506491)) (node (node (lf 5838921751) (lf 7305577262904345001996) (lf 5838921751) (lf 5838921751)) (lf 44535120453641) (lf 7449976939) (lf 109961632350236)) (node (node (lf 1035927981128999046) (lf 114359276273686) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 5436399631) (lf 132507057856721) (lf 138552156323916)) (node (node (lf 12148170901) (lf 129755660517446) (lf 12148170901) (lf 12148170901)) (lf 136904298930377) (lf 1693419988264583272) (lf 9298077842039919706156))) (node (node (node (lf 109962438189188) (lf 91268592222216) (lf 109962438189188) (lf 109962438189188)) (lf 12953575599) (lf 9003074085041038983332) (lf 3359055)) (node (node (lf 1279072875734867980) (lf 114358605185036) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 128106595147973) (lf 139104396091627) (lf 98967589650476)) (node (node (lf 1044928033423917192) (lf 7305658340891777351716) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 123159329734856) (lf 2007157) (lf 139654889193596)) (node (node (lf 16577388723) (lf 135255903092846) (lf 16577388723) (lf 16577388723)) (lf 6510321741) (lf 1711436585126035516) (lf 112161863598126)))) (node (node (node (node (lf 4630618117) (lf 9298276005921082507318) (lf 4630618117) (lf 4630618117)) (node (lf 105565331554472) (lf 127556503011396) (lf 105565331554472) (lf 105565331554472)) (lf 17114587351) (lf 3547567)) (node (node (lf 918820095354028164) (lf 7674737322161552801800) (lf 918820095354028164) (lf 918820095354028164)) (lf 1459221259681832964) (lf 62129454243913) (lf 3375473)) (node (node (lf 125905692598437) (lf 114359142055956) (lf 125905692598437) (lf 125905692598437)) (lf 8560262142083443769480) (lf 9298240007367613317292) (lf 123157382692916)) (node (node (lf 1062952877763674252) (lf 114360350015526) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 119311441748119) (lf 69826975031351) (lf 138548935098396))) (node (node (node (lf 2617319431) (lf 138552156323916) (lf 2617319431) (lf 2617319431)) (node (lf 1548349) (lf 8560262142076933308496) (lf 1548349) (lf 1548349)) (lf 1594336947366314084) (lf 3326245)) (node (node (lf 1220629) (lf 9076842994153359736840) (lf 1220629) (lf 1220629)) (lf 126458200129735) (lf 136904835899561) (lf 3539325)) (node (node (lf 10847144912193109417990) (lf 8560262109091584475156) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 114912724033677) (lf 1144046262788341934) (lf 131954281152576)) (node (node (lf 3691421747) (lf 8707836071577133973542) (lf 3691421747) (lf 3691421747)) (lf 1777753) (lf 140204310192311) (lf 139649252048936))) (node (node (node (lf 7305658333200028598407) (lf 7305577260705321746440) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684992669) (lf 130856380121176) (lf 12684992669) (lf 12684992669)) (lf 7852564549) (lf 3440961)) (node (node (lf 12282159239) (lf 8781316788803793485836) (lf 12282159239) (lf 12282159239)) (lf 48933703852101) (lf 16040943787) (lf 136349911810076)) (node (node (lf 57727112241189) (lf 7305793441184017317910) (lf 57727112241189) (lf 57727112241189)) (lf 5436448841) (lf 132507124990160) (lf 1966192)) (node (node (lf 12685058197) (lf 127557308317776) (lf 12685058197) (lf 12685058197)) (lf 136354476007624) (lf 136905775554777) (lf 139649520484396))) (node (node (node (lf 11476787339) (lf 108860778528776) (lf 11476787339) (lf 11476787339)) (lf 1564855) (lf 7047274535) (lf 3391835)) (node (node (lf 14832345229) (lf 127552744914956) (lf 14832345229) (lf 14832345229)) (lf 114912455614601) (lf 139104127639725) (lf 112161729380396)) (node (node (lf 11611234443) (lf 118758262374436) (lf 11611234443) (lf 11611234443)) (lf 1728595) (lf 139104933028083) (lf 7527046286976412385308)) (node (node (lf 12282290327) (lf 7674737355146901635140) (lf 12282290327) (lf 12282290327)) (lf 6241755165) (lf 139104597278908) (lf 7527091336166825705524))))) (node (node (node (node (node (lf 1138821) (lf 109963242962996) (lf 1138821) (lf 1138821)) (node (lf 9076653868811560468630) (lf 7969930296323065118788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16980353229) (lf 1720444884026638398)) (node (node (lf 42333143932939) (lf 130851011411976) (lf 42333143932939) (lf 42333143932939)) (lf 1581121) (lf 16577798375) (lf 3490145)) (node (node (lf 1826959) (lf 82473304375316) (lf 1826959) (lf 1826959)) (lf 114912455598217) (lf 139104396091597) (lf 139649520484396)) (node (node (lf 1417261) (lf 8560172045895129923620) (lf 1417261) (lf 1417261)) (lf 133055269986450) (lf 136905641205941) (lf 9297969746852769595420))) (node (node (node (lf 10000343173) (lf 136352327729216) (lf 10000343173) (lf 10000343173)) (node (lf 516157) (lf 9076734941847163109446) (lf 516157) (lf 516157)) (lf 12986944728738600517712) (lf 3244303)) (node (node (lf 1215997189164187654) (lf 7969930263337716285448) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 112163609419908) (lf 108807751488355205487820840) (lf 3277175)) (node (node (lf 810742502202318980) (lf 1212436) (lf 810742502202318980) (lf 810742502202318980)) (lf 128656552321162) (lf 8523735087) (lf 105565330604086)) (node (node (lf 11142328850567594852366) (lf 1359910) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 135804250415255) (lf 140204444672231) (lf 98967321215016))) (node (node (node (lf 4764917767) (lf 139654083887216) (lf 4764917767) (lf 4764917767)) (node (lf 4094074909) (lf 9076843033735778336848) (lf 4094074909) (lf 4094074909)) (lf 1990887) (lf 3326247)) (node (node (lf 99516339626117) (lf 134149546344456) (lf 99516339626117) (lf 99516339626117)) (lf 1646665) (lf 136904835670185) (lf 3506559)) (node (node (lf 127004935774343) (lf 134150351650836) (lf 127004935774343) (lf 127004935774343)) (lf 8707854109071898132676) (lf 62129856913489) (lf 1638472)) (node (node (lf 16308953267) (lf 114362363281476) (lf 16308953267) (lf 16308953267)) (lf 6510288969) (lf 9150697582724241866934) (lf 9297942734051098345516))) (node (node (node (lf 9740205152082650513412) (lf 82472499068936) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362592311) (lf 135255768875116) (lf 4362592311) (lf 4362592311)) (lf 15638241445) (lf 3195205)) (node (node (lf 5972877333) (lf 8560036924712169029644) (lf 5972877333) (lf 5972877333)) (lf 57729259970569) (lf 68726792478797) (lf 105564391079976)) (node (node (lf 11342766217) (lf 8560226081394077073430) (lf 11342766217) (lf 11342766217)) (lf 7584096337) (lf 16577896691) (lf 136354475212896)) (node (node (lf 9002857884217955877012) (lf 129756868477016) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810643) (lf 16712114409) (lf 7084369475098456277038)))) (node (node (node (node (lf 1204363) (lf 9298239976024551850036) (lf 1204363) (lf 1204363)) (node (lf 12953510057) (lf 9076734940747651481668) (lf 12953510057) (lf 12953510057)) (lf 794719) (lf 1148553160883421374)) (node (node (lf 95118293049483) (lf 7674728314962298044424) (lf 95118293049483) (lf 95118293049483)) (lf 175926223028284) (lf 16040911047) (lf 3309923)) (node (node (lf 1843393) (lf 90169885884436) (lf 1843393) (lf 1843393)) (lf 128107668971721) (lf 139104127590573) (lf 1425454)) (node (node (lf 130303739125925) (lf 114360215797796) (lf 130303739125925) (lf 130303739125925)) (lf 65426915254295) (lf 1117027414004498612) (lf 7527136358968959959068))) (node (node (node (lf 11074117765) (lf 136352864600136) (lf 11074117765) (lf 11074117765)) (node (lf 1564861) (lf 8707908146763358076998) (lf 1564861) (lf 1564861)) (lf 1585320401323098192) (lf 3473693)) (node (node (lf 10134659219) (lf 9076734907762302648328) (lf 10134659219) (lf 10134659219)) (lf 1630279) (lf 108807751488355205353373736) (lf 3539321)) (node (node (lf 1026919682631049348) (lf 8560172037099036901396) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 59928551661581) (lf 132507192058031) (lf 131953610063926)) (node (node (lf 131404458745999) (lf 107763280150566) (lf 131404458745999) (lf 131404458745999)) (lf 135804116066455) (lf 136905775440055) (lf 9150503887250951602216))) (node (node (node (lf 11208302727) (lf 9298276037806919712880) (lf 11208302727) (lf 11208302727)) (node (lf 8389107741) (lf 134154378182736) (lf 8389107741) (lf 8389107741)) (lf 7315726437) (lf 3359031)) (node (node (lf 98966516703364) (lf 6124985642184786214924) (lf 98966516703364) (lf 98966516703364)) (lf 40136939708425) (lf 9150634525732254580904) (lf 98966515908636)) (node (node (lf 819750800968704134) (lf 7305658333195195957270) (lf 819750800968704134) (lf 819750800968704134)) (lf 8707854107422429315212) (lf 132507192107241) (lf 1671244)) (node (node (lf 64324987297813) (lf 114362497499206) (lf 64324987297813) (lf 64324987297813)) (lf 123709622509769) (lf 66528440393833) (lf 9297978762848117375020))) (node (node (node (lf 109960357789828) (lf 8707538817509052563464) (lf 109960357789828) (lf 109960357789828)) (lf 8523341879) (lf 16443547845) (lf 3211591)) (node (node (lf 153937533648904) (lf 107761535320076) (lf 153937533648904) (lf 153937533648904)) (lf 57730333745161) (lf 68726792429645) (lf 138549740404776)) (node (node (lf 15637749925) (lf 8707908120375079010326) (lf 15637749925) (lf 15637749925)) (lf 132505178579145) (lf 16577880243) (lf 139654083887216)) (node (node (lf 11437512780695877238806) (lf 1900648) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1728715) (lf 1711436585663037532) (lf 9371810776238875213870)))) (node (node (node (node (lf 2483101701) (lf 109963377180726) (lf 2483101701) (lf 2483101701)) (node (lf 16711688373) (lf 118760409858116) (lf 16711688373) (lf 16711688373)) (lf 15101321431) (lf 3350935)) (node (node (lf 112710479093893) (lf 9002893888271801679880) (lf 112710479093893) (lf 112710479093893)) (lf 1581245) (lf 15503777959) (lf 3342697)) (node (node (lf 10773348927599102173188) (lf 91269397528596) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 7969930299079227113608) (lf 9298240007368016167084) (lf 100067638165556)) (node (node (lf 846771849111306380) (lf 8707908128071660404772) (lf 846771849111306380) (lf 846771849111306380)) (lf 103367511432038939215052822) (lf 69827109511255) (lf 9371864809538799108124))) (node (node (node (lf 13221798021) (lf 9372081006510169096264) (lf 13221798021) (lf 13221798021)) (node (lf 1564843) (lf 129755660517446) (lf 1564843) (lf 1564843)) (lf 15101272273) (lf 3195173)) (node (node (lf 14161207443) (lf 118756383326216) (lf 14161207443) (lf 14161207443)) (lf 118210990497927) (lf 132506789388489) (lf 3416479)) (node (node (lf 10847144912193109426215) (lf 8560181044298291658772) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 130305886871749) (lf 1144046262788374758) (lf 112163071557696)) (node (node (lf 1071961176664260750) (lf 8560226090190170095654) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 9076770979996205891734) (lf 135805995245751) (lf 131952670539816))) (node (node (node (lf 11208417415) (lf 8707493781512778776584) (lf 11208417415) (lf 11208417415)) (node (lf 12685058221) (lf 8781713147352444665944) (lf 12685058221) (lf 12685058221)) (lf 7852630117) (lf 3350935)) (node (node (lf 12282159251) (lf 7969660049559096819724) (lf 12282159251) (lf 12282159251)) (lf 57730333745223) (lf 16040960235) (lf 112160655638556)) (node (node (lf 1035927981531652230) (lf 118757322850326) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12322920488879407054918) (lf 1085498367919587536) (lf 139651667968076)) (node (node (lf 16443154611) (lf 135253218738246) (lf 16443154611) (lf 16443154611)) (lf 123159866687688) (lf 1693419988264583256) (lf 117659287601196))) (node (node (node (lf 1006739467) (lf 8707610875103090622472) (lf 1006739467) (lf 1006739467)) (lf 1581247) (lf 1892455) (lf 3359063)) (node (node (lf 10537312397) (lf 8707836057283482812428) (lf 10537312397) (lf 10537312397)) (lf 110514274869385) (lf 132507057873101) (lf 100067101294636)) (node (node (lf 1400875) (lf 8707610890496253411364) (lf 1400875) (lf 1400875)) (lf 131955422757064) (lf 68727597867109) (lf 6641584557038233780252)) (node (node (lf 12819292327) (lf 1949806) (lf 12819292327) (lf 12819292327)) (lf 8389402717) (lf 139104664527037) (lf 9371864819434403758126)))) (node (node (node (node (lf 2483200005) (lf 9372080996614564446262) (lf 2483200005) (lf 2483200005)) (node (lf 136352328237236) (lf 129755526299716) (lf 136352328237236) (lf 136352328237236)) (lf 1827031) (lf 3211529)) (node (node (lf 918828892453707914) (lf 7969885227341442498568) (lf 918828892453707914) (lf 918828892453707914)) (lf 1459221259950268420) (lf 66527500754985) (lf 3408241)) (node (node (lf 125905424130181) (lf 118757188632596) (lf 125905424130181) (lf 125905424130181)) (lf 8560262142083443753096) (lf 1957999) (lf 131953475846196)) (node (node (lf 8707709974640019669132) (lf 127554489745446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 122610110881991) (lf 113038991888536552793096246) (lf 139648446742556))) (node (node (node (lf 4764803079) (lf 139651667968076) (lf 4764803079) (lf 4764803079)) (node (lf 4362575925) (lf 8707836094666878156880) (lf 4362575925) (lf 4362575925)) (lf 1892581) (lf 3162407)) (node (node (lf 1946329107) (lf 127552476479496) (lf 1946329107) (lf 1946329107)) (lf 117661167575174) (lf 128108474212521) (lf 3359103)) (node (node (lf 100617059377319) (lf 8707836061681529323540) (lf 100617059377319) (lf 100617059377319)) (lf 130306155323533) (lf 1144045712696983726) (lf 136352327729216)) (node (node (lf 12282405043) (lf 118758396592166) (lf 12282405043) (lf 12282405043)) (lf 66526963769431) (lf 135805189939383) (lf 6641611587432091074604))) (node (node (node (lf 1122313) (lf 7674512142180183867400) (lf 1122313) (lf 1122313)) (node (lf 16980091053) (lf 134154915053656) (lf 16980091053) (lf 16980091053)) (lf 6778560549) (lf 3506497)) (node (node (lf 14429642887) (lf 9076464693983683182604) (lf 14429642887) (lf 14429642887)) (lf 57729796874309) (lf 15772246187) (lf 138548935098396)) (node (node (lf 57727112241161) (lf 7674728322658879438870) (lf 57727112241161) (lf 57727112241161)) (lf 6510223437) (lf 132507124957392) (lf 2031736)) (node (node (lf 16443220149) (lf 129756331606096) (lf 16443220149) (lf 16443220149)) (lf 778333) (lf 16712130805) (lf 9150666019036560490540))) (node (node (node (lf 13624270987) (lf 114358336749576) (lf 13624270987) (lf 13624270987)) (lf 17114325175) (lf 7986864231) (lf 3318163)) (node (node (lf 990895282651824268) (lf 1163278) (lf 990895282651824268) (lf 990895282651824268)) (lf 128107668906183) (lf 130307900154029) (lf 1409068)) (node (node (lf 15772000427) (lf 127554355527716) (lf 15772000427) (lf 15772000427)) (lf 5839151123) (lf 136905641320629) (lf 94568469331996)) (node (node (lf 16577388711) (lf 7969885260326791331908) (lf 16577388711) (lf 16577388711)) (lf 8389369885) (lf 139104060407996) (lf 7379562419573154644020))))) (node (node (node (node (node (lf 1204357) (lf 112162266251316) (lf 1204357) (lf 1204357)) (node (lf 12953510069) (lf 8560226106682844512324) (lf 12953510069) (lf 12953510069)) (lf 14832738461) (lf 140204243271902)) (node (node (lf 42333143932933) (lf 134149546344456) (lf 42333143932933) (lf 42333143932933)) (lf 175926223028284) (lf 15638257863) (lf 3514795)) (node (node (lf 122058542596238) (lf 8559964871516177481748) (lf 122058542596238) (lf 122058542596238)) (lf 128107668906181) (lf 139104396091565) (lf 98967723868206)) (node (node (lf 59926403915789) (lf 107763145932836) (lf 59926403915789) (lf 59926403915789)) (lf 1761367) (lf 139104664461493) (lf 9150404801462079504412))) (node (node (node (lf 11074084997) (lf 138551351017536) (lf 11074084997) (lf 11074084997)) (node (lf 499763) (lf 114362497499206) (lf 499763) (lf 499763)) (lf 1585320401457348696) (lf 3424537)) (node (node (lf 11745222795) (lf 8560226073697495678984) (lf 11745222795) (lf 11745222795)) (lf 1026932878649892996) (lf 108807456308923179341512744) (lf 3342711)) (node (node (lf 1026919682631073957) (lf 7305793440084505690132) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1679437) (lf 140203907735787) (lf 109963377180726)) (node (node (lf 96218744414351) (lf 7305793449980110340134) (lf 96218744414351) (lf 96218744414351)) (lf 135804116164807) (lf 140204444672215) (lf 9297969753449839362088))) (node (node (node (lf 4765048839) (lf 138555109113976) (lf 4765048839) (lf 4765048839)) (node (lf 8389107765) (lf 127557308317776) (lf 8389107765) (lf 8389107765)) (lf 1990891) (lf 3457325)) (node (node (lf 85771907383428) (lf 135249057988616) (lf 85771907383428) (lf 85771907383428)) (lf 44535120453701) (lf 9150666052579048063176) (lf 92369446043676)) (node (node (lf 100617059360903) (lf 6125057705276382412822) (lf 100617059360903) (lf 100617059360903)) (lf 8117504253868195217548) (lf 62129722695761) (lf 131954818023496)) (node (node (lf 16308920467) (lf 118760409858116) (lf 16308920467) (lf 16308920467)) (lf 8120967257) (lf 9372063017957162926262) (lf 9371729710346070769708))) (node (node (node (lf 110512261111943) (lf 7231799291609604079624) (lf 110512261111943) (lf 110512261111943)) (lf 4362592303) (lf 16443613413) (lf 3293509)) (node (node (lf 5972877321) (lf 108861046964236) (lf 5972877321) (lf 5972877321)) (lf 57730333810761) (lf 68727060930637) (lf 109962437656616)) (node (node (lf 15637749927) (lf 114359276273686) (lf 15637749927) (lf 15637749927)) (lf 62127843418185) (lf 16443662547) (lf 139653010145376)) (node (node (lf 1499191) (lf 135254426697816) (lf 1499191) (lf 1499191)) (lf 1810635) (lf 16712114393) (lf 100067235512366)))) (node (node (node (node (lf 80273610948740) (lf 7527136373262611120182) (lf 80273610948740) (lf 80273610948740)) (node (lf 16711688375) (lf 114362363281476) (lf 16711688375) (lf 16711688375)) (lf 8523620447) (lf 3195139)) (node (node (lf 112710479093899) (lf 7969876220142187741192) (lf 112710479093899) (lf 112710479093899)) (lf 21475369022) (lf 16040911015) (lf 3178857)) (node (node (lf 15033958556) (lf 91269397528596) (lf 15033958556) (lf 15033958556)) (lf 119311039013001) (lf 130307497500845) (lf 136351119769646)) (node (node (lf 103915460010125) (lf 8560262117887677497380) (lf 103915460010125) (lf 103915460010125)) (lf 65426781003847) (lf 1135041812513980596) (lf 105563585773596))) (node (node (node (lf 13221601413) (lf 139651399532616) (lf 13221601413) (lf 13221601413)) (node (lf 1548467) (lf 9003056051943247773766) (lf 1548467) (lf 1548467)) (lf 15101321425) (lf 3490077)) (node (node (lf 12013707411) (lf 114358336749576) (lf 12013707411) (lf 12013707411)) (lf 5839069255) (lf 132506789404873) (lf 3187075)) (node (node (lf 30239724216359) (lf 107762072190996) (lf 30239724216359) (lf 30239724216359)) (lf 100344827939109294114947084) (lf 140203907735727) (lf 136351656640566)) (node (node (lf 855780147877691534) (lf 7674737338654227218470) (lf 855780147877691534) (lf 855780147877691534)) (lf 9076798002144061571270) (lf 136905775308983) (lf 9371864816135868874792))) (node (node (node (lf 13355786375) (lf 9372081032898448162936) (lf 13355786375) (lf 13355786375)) (node (lf 12953559221) (lf 135253889826896) (lf 12953559221) (lf 12953559221)) (lf 7852597349) (lf 3408183)) (node (node (lf 1237015) (lf 81373255860236) (lf 1237015) (lf 1237015)) (lf 48933703852103) (lf 9150666052579047833768) (lf 100066027552796)) (node (node (lf 1035927981531660455) (lf 8560036930209727168534) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 8707854109071898083468) (lf 132507192107217) (lf 131955086458956)) (node (node (lf 11363716799950764785684) (lf 118760544075846) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 136904298930391) (lf 66528440393817) (lf 9371765739143089799212))) (node (node (node (lf 900812293645844612) (lf 90169080578056) (lf 900812293645844612) (lf 900812293645844612)) (lf 8523341871) (lf 16443547813) (lf 3391821)) (node (node (lf 1279055281468375052) (lf 8560181039900245147660) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 114912455614661) (lf 68726792233005) (lf 139649252048936)) (node (node (lf 128104447385737) (lf 127553416003606) (lf 128104447385737) (lf 128104447385737)) (lf 132506252353741) (lf 16309182643) (lf 138555109113976)) (node (node (lf 11437512784544503480342) (lf 130857722298476) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 122060556353738) (lf 1711436585663037500) (lf 8855337970971087274030)))) (node (node (node (node (lf 4630585349) (lf 9371864823832450269238) (lf 4630585349) (lf 4630585349)) (node (lf 16711590057) (lf 8707908145663846449220) (lf 16711590057) (lf 16711590057)) (lf 17114603743) (lf 3449251)) (node (node (lf 112711552835717) (lf 9076680864566774104072) (lf 112711552835717) (lf 112711552835717)) (lf 1459208065542299652) (lf 9076870068535266164902) (lf 3244397)) (node (node (lf 99517413531813) (lf 107762072190996) (lf 99517413531813) (lf 99517413531813)) (lf 8560226109437932765320) (lf 9298240007368015970476) (lf 105565196386356)) (node (node (lf 1062952877763674276) (lf 127554355527716) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 119311441748167) (lf 69827109511223) (lf 131951865233436))) (node (node (node (lf 7231862348606289805445) (lf 117661435084876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466539) (lf 130855172161606) (lf 1466539) (lf 1466539)) (lf 1013431976714764496) (lf 3227941)) (node (node (lf 14161436819) (lf 8707908112678497615880) (lf 14161436819) (lf 14161436819)) (lf 127007083520135) (lf 132506789388457) (lf 3441021)) (node (node (lf 10847144907794660253702) (lf 8560226080294565445652) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 112713566560397) (lf 1080995317913796782) (lf 1572928)) (node (node (lf 1071961176664227982) (lf 114360350015526) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 9076798002144061472918) (lf 140204310323415) (lf 136350717116456))) (node (node (node (lf 13355901063) (lf 81372987424776) (lf 13355901063) (lf 13355901063)) (node (lf 12685058205) (lf 9003074076237361938520) (lf 12685058205) (lf 12685058205)) (lf 7315693637) (lf 3375425)) (node (node (lf 14429642899) (lf 8559955859918876213260) (lf 14429642899) (lf 14429642899)) (lf 48933166964745) (lf 15906726091) (lf 1277980)) (node (node (lf 1384489) (lf 135249997512726) (lf 1384489) (lf 1384489)) (lf 12322920488879407054862) (lf 132507124990184) (lf 1753174)) (node (node (lf 99517816152213) (lf 1622086) (lf 99517816152213) (lf 99517816152213)) (lf 136354476007638) (lf 1693419988264484952) (lf 131952938975276))) (node (node (node (lf 9597722763) (lf 91268592222216) (lf 9597722763) (lf 9597722763)) (lf 17114341567) (lf 7986815079) (lf 3490135)) (node (node (lf 12684861589) (lf 118756651761676) (lf 12684861589) (lf 12684861589)) (lf 119311039013063) (lf 132507057873069) (lf 105564659515436)) (node (node (lf 3154485291) (lf 91270471270436) (lf 3154485291) (lf 3154485291)) (lf 131956429430988) (lf 68727597867061) (lf 92369446043676)) (node (node (lf 12819292311) (lf 1998964) (lf 12819292311) (lf 12819292311)) (lf 6510321693) (lf 139104597410012) (lf 9298276001523035996206)))) (node (node (node (node (lf 4630683653) (lf 9298059838636526469184) (lf 4630683653) (lf 4630683653)) (node (lf 136351657132200) (lf 7969930297422576746566) (lf 136351657132200) (lf 136351657132200)) (lf 2089183) (lf 3326217)) (node (node (lf 918828892453707908) (lf 8560181037701221892104) (lf 918828892453707908) (lf 918828892453707908)) (lf 125907840344261) (lf 66528037642313) (lf 3482023)) (node (node (lf 99517413499013) (lf 127553281785876) (lf 99517413499013) (lf 99517413499013)) (lf 630859) (lf 8523751535) (lf 136351522422836)) (node (node (lf 1062952877763625100) (lf 129753513033766) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 122610110881943) (lf 140204444672243) (lf 9298275991627431346204))) (node (node (node (lf 2617368583) (lf 9372062994310682837068) (lf 2617368583) (lf 2617368583)) (node (lf 4362575917) (lf 118761215164496) (lf 4362575917) (lf 4362575917)) (lf 1925349) (lf 3211559)) (node (node (lf 1946329093) (lf 9003074032256896827400) (lf 1946329093) (lf 1946329093)) (lf 126457260597382) (lf 136905372803273) (lf 3383707)) (node (node (lf 96218610196615) (lf 118757188632596) (lf 96218610196615) (lf 96218610196615)) (lf 130306960629957) (lf 1974385) (lf 138551351017536)) (node (node (lf 12148170899) (lf 8707908129171172032550) (lf 12148170899) (lf 12148170899)) (lf 6510288983) (lf 9372063017957968363734) (lf 6715398563727063498796))) (node (node (node (lf 4899020807) (lf 7969660047360073564168) (lf 4899020807) (lf 4899020807)) (node (lf 16980091037) (lf 135254426697816) (lf 16980091037) (lf 16980091037)) (lf 15906709733) (lf 3522881)) (node (node (lf 14429905047) (lf 81373255860236) (lf 14429905047) (lf 14429905047)) (lf 44535120437257) (lf 1071986469458493610) (lf 139648446742556)) (node (node (lf 57727112224777) (lf 8560172038198548529174) (lf 57727112224777) (lf 57727112224777)) (lf 7583965261) (lf 132506990739664) (lf 2064508)) (node (node (lf 12148056213) (lf 135253889826896) (lf 12148056213) (lf 12148056213)) (lf 761939) (lf 16712130793) (lf 9298276000423524368428))) (node (node (node (lf 13624500363) (lf 118756383326216) (lf 13624500363) (lf 13624500363)) (lf 1564847) (lf 7986798631) (lf 3375457)) (node (node (lf 1237135) (lf 8707836058382994440206) (lf 1237135) (lf 1237135)) (lf 119310502125705) (lf 139104396091621) (lf 131952938975276)) (node (node (lf 11745452171) (lf 134151425392676) (lf 11745452171) (lf 11745452171)) (lf 16309215443) (lf 139104664576181) (lf 9371720694350722990108)) (node (node (lf 16577388695) (lf 8560181070686570725444) (lf 16577388695) (lf 16577388695)) (lf 15101305037) (lf 1139544861982818492) (lf 7527136372163099492404))))))
set_option maxRecDepth 524288 in
private def p18674 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a2a5c4c0d305612cfe1168204967311ec2408988960700a4027806c930b007c22d4983837e02e2256c1c3017112ae59f82b0887312b421c84aa8d7f013c15e46b5838e02e2355c41f020d1a961918080837309e40dc469f846e081214bcaa5052d1a6619482988d0f1a1c4c482dd13051a363488aa505350b0624682c08d170ca4581468785a20b1c4c24685891e054233ec495058119862458b388c631984318467b8d0e1a12000c67d000119c634f86708c971aac32543e18d6a0f82337c6b50cdd193635f864c8ca71a64352443b8d1a10ea309c68b08750f8633d83e08457194c11540018c2600025b6c48d05752d1e0258b5c9657011c5a34b2388b22c8a357c4171655007600e86ae94e30934538420380aa080a57cc49116d92b5e02a8ad6955f09f457c4a8780b22aba0cfc405150d06660cc8231033d01be01482f500dd2e1e02782be970b013c55cc48d057d1a8e23b8ab90d452e0e26a85129703012c0354a7b84f229ea5bfc04d02ca2ac25bec02516092dee0f8823896f301240364b7780d62dd600280aa96e71a3c2534b7181c2001c0354ab98d1e12a2101c20315712dbe249814e8b2312442c84b5395060a1a590c05504062c825a6c05305852ac62498b4c8d2b0164558461f8c3e1a5425343ab87562d4a1a0c05706812db602b83ad05812b862078ae0968b118c5a24b6b82ae01c25b4c4470a6d2d9e012806c8cab121c18082be8c8b167432a864496cb16bc1da4b6382e201c25b0c02500d52d7e21f853696bb008c0354b5b88c213325acc231035d2d5e011806c96ab076c0e982388683121c1a04b3588620f6a1a0c2fd16690cde1a0833707dd2d4e1d383ee8d4f167c22446558caa1a9a5a8c48705e62d3e23184cc969b07f40a94b4b89aa14da332c1810471187630e8664969311fc0f48138968b00cc5a24b47890204e256bc48915ad2d1618382a89687000c32f4b418006002c0634b3f954a19b259ec3eb06890e7e223853c87370e7c1cd83ee9677111c2c4445b88b60a6a59cc5c10a6211221dbc7690a3e1dc21dac3b507d20eda55dc05915752cde2b2846d08911a8e0f48b328c8311842f184cc8c4b029432086a30c492cd61d182c0966711ec0218138966315942ee85c4965f0c440384b2d80a60afa551c059154516461d082ba8b1709f43044125805a049228dc5910882162a28bc51b087e145a595c22d0c152ca61b583ff069d191e34f8646904f15dc4134b2788f212a2592c471025907e60fc81f304711a5632a8694964700640c381128b8f135428c45c38b8611142e34b218926055255bc273156d2c7e055817b00ee067258ec3ff0555194635586509637065c0cf817b01352c6603b809a962f05ec0074b15834214da31ac0150c691a8634c86a0962706f411c4b11891e112205ac0b507360e12358c7190aee1d7a31ac2d302b200ec08980650c6a1876358861c8d1f14ec3474b0f82f206ba586c309161700a41544b0989061322583c26705111aa635b85d50c2f185c35445ed87ea17b2357c01900422342335c6af0cd52c16025806c9607114416e82988c43188431b4b018a6e05e411c4aff8ace0fba57ec45105c212a204fc41f0506182a04ec09d000a027a57dcaef084d2be620d85bb0c112bde25f836d0abd2bd613b859f0c112b461338ad095e7092c27785f295e310a4577c28d15db1a14343865c95d717f426a80c895d309dc3054ae7880a17f2066c3650a3e292a064c5fb0bfa1594233844880e7032400380cc80e301cc00180708c2300cc152460f800218443074ae589b20c9256dc05715b52b8e2cf860907d215c2570c42915bf181456eca6f0cfd189e355862695b70eb424882c295b3118c1514ad783f6059c0a94ad5838a08e2569c03301952b46121828c959f11a419f82aa959b0ea41f74acb958e1a42564c471006a0a9a333c67d0ccd2b1e3588634958b0be4561c487057d18ee05782388c2b185431d46798d3219e2560c119001d2afe26a8534957b055424784930c192aee24a82be9573124c0a94ab782f206d255ac56d0b892ace54f8428956312541614aaf892a0552556c3ff06d60d1a310c6a30c4119ce35f86728d2f1a8c34b4aab8aca1622554c3ff068d2a9e20082590bf92a963588664954712540a946758d7e19d2550c6290d012a7e35986808cef1a1c33b4a9d8cce19f431c4a9b84a22a3254cc6650d621a4234dc577048e17c22a4c69b0a912a5e2458534952b05e40d84a93890a131a268c43d0b81133e267843d09a12a4622284470a692a3e21e843f0a692a1621686b88d7b020c2708a8c8a97152c34dc6bd0d7e1a6a53ec24914f91806209851f0c01089e1228a8483d7089c0f541b9840a08dc0dc4a8d82f2066a545c51f14d52a2619183ee950f097428885fe950b0ff42bb85f095071964314c6b50c512a0653a828894ff045c12a819494fb0ff427485f294f706f453cc17904aa08e253bc3fd01e129d6359865894e706ec0f54a7187fa17c232fc46d055118f6319853b8d5e18f229cc539088614ea30dc61b0cbd192635f86488d3b15242f9869d0d671ad43594a6f8d7e1af2536c255032d29ae134841314d31814317c28d0c331af435f8656885b186431742918e0202243a8428f86ca1034214422585220894147442b86420d121eec42d07ba10aa533c265051d) (ReplayFast.packedGroup 6 0x33060df800e997f12d42af4c8d880e03f22dcc5b9191932f6650800300520b0c18d4cbb836232dc0da4cb986420c8c0c14669805a19a265bc05102a532d61108cb3822e05ca658c4bf0ab932be0e08238995b110421e85c498ff31fc0f24cab847205f42244ca997020cfa653c02f0555329600680e08c7b18f408a4ca38ad61122650c31d0626013c1614c9f809a053264ec049067d326e03d818299332f4462f809e992f09540cb8c9583a208e2649c41f0c0d32462998448991f07440ce4c8d8b6611225ddc17d1775322e1328a809913096c04c819a8b5316a45e84c878c52320a642c27b0471320e32c8224868b0fb41a24c1189ce3042640cc7d0be511ce14f847298ff08dc0ce4c7d8d76186c11245a38b4616b42244c7b84aa048463cc179032d312e294852d089107be16581ee988f090c6234671849219c2619c46d186518161378604865f0d7419746c3848a1b0a5e5c15f17951a6600c8698953b008454e401f803e0a6a624c24918912f961368be4964f096459346ab849a1aaa5e9c04717a511be2378c4a979b00cc5e64c6788da319a5d3c035174d30a62048c2897af05bc5eb467d80b219f2592c035164931de1f98369085131261fd8c4898eb0fdc12283c7084e2a846204143828601240b94be588222f922c5c4170b1531ce1ff836f086d0a1e11f828698670a8c2038c3298e3103c2134c6f828231b622481c114f105060a0852d152931ae20583f7084d31a6297809e8c07109c56e860297b709e45ed4bd1883e2f42593c5830bf11aae1fe80f28d4f08d41168509033514460198c0087c31444573438f871e0f82346c5a50d4d0cfe14186aa84530cd419f83ee83df11e400b845103de2c9c1e184ab053507be00b868c83db07bc11481ec98cf00cc1554c6589aa123429a4b7380060afa30acb43057d04de5b98136839b1174010845b039a185258ac481008e14ec58a813698c7008422e811298c30ca43944c518a26025c28a4b89834204da335c53b0cd62e24595429988a20a62177c2ef18a12ace55985f2832700b423581930251317e245853698bb18f40894c5b8046026a62cc3fd049a17ca5dcc0591771315e1fe85f2989f0a4436d4743840a088237cc46900520c1462746218e861b4c04486f882c7058c264408b8c42022a62ac4470a312f2e01e8bca98a713545884c5188d2313e19c82a6989b110c28c461f85b2187a5d5c49500b22eaa625c1e1024d312604480f289eb13d428084488ce30d741f9808901e619c41974c4787ea2ffa622c41d0b5e037c1d946518ca2196a621c4d907dd31061fb86c2987f035c06e800e865f0fcc1974c3d89fe13cc2244c3b8afe161c2244c39881e2f8456e8426986f111421e858c986b0c7418a848705852f861368be0986711b432f82a9012b025407e4c3187da0fac1d94c2f940e229c1668a20985b0b7c16e88bc9857283c44c82eb1435135e26b83249853097c2fd407980f20fba605c4091815062611f818892eb21c44ca815d12e9309e14085a78b4e06de20d8608836706dc11a81b295e70fcc35c8af2984b14bc611443b89d60d7c21d4c238502182a144c289184318643014c1f87ea1a6a60ec3810171306e12985fc98330f941d94c1780a20532250c4a113d9305620d8ae8982711ac0944c1187f217ca607c6a914e13036235812697c3103c5f0418982ee0622605c25f0bf930261fc8af2865f0c7c19745498b0617ea21dc2690a3e104c2a44001800210ea603c50309ee11225f9c41117e53016134860297eb104c5fa46778cee0e4a601c40104ba105c13e85fd0c12182c27d80c897df09745f746058a421812600c46905512ffe1448bfd94ea17ca5fdc3ed06952fe620085fa97df10045f74bf7891e053a064c48b019126760ac899c8d5b186c3564bf58a3e18125f9c5950c052fc6235812a86af0c7c1ab4bef8a0e17f235cc6b90cf6108a5f6c1e30a3515262a4860497d7122c2df4be989220aea5f3c5250c091b0e06080f08d831b04359869a8bab175430b86c297cb166c3014be384da2f862cb86028d8b12240a746718ce218b233bc6770d892f7e237812697bb0c941f74bdb827a06ba5ecc05705792f5e2328bd5804e04a25e9c481026d02be05781c8974701445d14bd1850618225e2c05315711a16028868496d311145b4447188e22f125e0c031178115a62b481c8975711c401a8baa979f01540fd8152979b0bc41544ae588e200d4155407980f22b925e5c47905b20054229861e9793136c0c14bc7888e10fc2c64bc5806a0aa230fc61f00c90e761ce839707dd2f0e19883ee8cbf00cc32f4bc182da11945dfc1df02552ef602b8ac2965b121c596469988ba1a625ddc32109bd2cb617c8b2c977312540a84bb796ea01b25dac4cd0906156a5d9c2991532129a5d8c3e307652ebe21e82be975b0954546466988ca04a230ac6690c2a045254ec45d02262a7414d4bab82a605440958a7b02512ea61878070974f11c40944655809e19525d2c02700d50d3e17d806c86930d241f3834e974706ac24781548d0b06ac3424ba1870615b405c4b9f815a2b4a5cec181089116761c6859c9737110c28944a39532128a5ccca8f16112e5e241845f0a9a13225cac45f09912e4e20c8436972309f411c4b8f880217da5c6c48d05851a8e22886a297170ffc1a2468b8036)) (q (ReplayFast.packedGroup 6 0x1daa275c4eb09d21d4a6efc483091e05ca254c47b095104de23d81368a4314845704ddd849613a4559454984b210042a44a7984ee182229bc25514f2323429b4dd99bb2289c50182db145537666ec8a15058e28fa6ecc2ad059e37626edc3210695376650782c9144d30866108d9e907313bc41c4dd787d210da6eac2530bf131fe12a811718fd323e12a8237191d36ce20782431b652ff612184e917fa0a1a6dbc5831b6d374e1fb86d69ba30f1c1ee4dcf9b0e0a2a6e6c25319a1361e6c3865c9b97121c15d4dc9847a0a2a6e3c40b077a109a6e2c24501e136ee137860283df36ec17282d9138500f601e81ee9aef09746bb4be784de2f9a620c2451881354e0e38d5295670fd45594cc184ae333c66081e48fcb09b43f24b5384822d4a56fc40f15be109a3f5c26904ce09943f54249911e0b7445840f3849203ca5a9cb5301e5370e43e81591335370623682aa9b7f2a146044c9598121bda1a1c34319290f161e287449b7b080c1d74dbb93920b344e84035806a0a926d2cda3111e36944584db9910221e4165887a9b6f09642ff4c05881e30126dac40f1b6709a45784db187ba36be57682249b5b02c40634dab881217fa6d4c317053e11223a5c26915c11d2611b81bd19751c9e3a4874b18721c9a6d3c2e51409368e6d18a11059a28a26d2c2cb1139368e16c82e513f936861f987f29b3f090c68e4d9d88d614626cdc3f30e99364e61c87289677119c59d85189053118c15447af8b2e166c41447ad87ee0fcc3c94035806a364a301c40f0c051ea63d787ad18721ea262ac44118a9366627f850505552f562358bd4989b10f46264cab84aa32aa3cdc3f507ee1e6a6cbc6291891365650f8a3b05b22292653c469054532562348ca683b3076464a4b91837a2e426c9c255005e00cc63f482d878e0f144164d918842043a6c7ccc104713636222843d0b1125ee3598c0891d323a40c3897a9b170f1c412483b87ea0fcc41d4d8992aa21fc071891c9b0f19ec1ee4841877e0f1c4204d85878e175a6c1c23f04861c0a652c009194936063178bf2840308040834125974e303409283489ab304444c04c57849a18a435986ab18ae020c6ac41f1847207c40d7412d88d604b2100c201047133a608c8ce89aff0f5c4f44d7d8bc227a22a3c54713c1032612f80c89af7356c6b94d7583fe0872100c2011ae935e60118b189a77001469d4ca399460fba6bbc50d0b0217e26bac0b31ae715b40e44b4784b62d1a6b8c23d151535be0ae89a497bf2f7c60685f89adb068c4d24d6b806206526b4c5a106fe0eba6b3c5a10b56301a644c5091911359602e80ec873f11141cf43e184ba0f826b1c25d047135861bc89e09abf046c0cc4513832a135423585129abb01f41924d5b801a002c0554d5989c20662665c3c31995355e2b783810391355609e8279152929a61348a689aa70e0c2b84967915e24e407189669aa3071c11c4d4f801a001c04d4d4d801a026a6a5c23d1a3935262628ac29a8f2d4c3614d458232025c0cc4d438a0a17da285c4050a1535061b68d3f8986157a69ec2530bf5142e28585810bed336613e8cd89a77000c0554d1784f6345a075c0eb0c5534ce132828680f706a403d4d319a6634c20e7c0c1039d34e6232812a9a6f11940cc4d35818203ba699c6310d76089a698c3fd0d851af612683fd0c521acc35586bd0be52fd61368bf49a5f001c005806a9a5b09a45fa4c918a623242047c17f011e1a92695c35313ad2f8e1348413051618645f14d29888e110c2e245158886145206dc0db01aa003a693c4bd06f134960da81af091e054a5e4c2590a9101ee03d8bc88193102460580c909aa027a691cc9d00d902562038257012934861c083ee81d7189c0754c85837a321265cccb90471347e142810e9a3b09a41464d1b809201aa68cc41d020d069613785210349345e20e80df020d124e24985c099eb120c67a499d8a0e302a437c86f12fa2674440486f90de05740af89709a2b012402681ae81932f44064809e9a2722244d28cf982b22602439c25503a233e2437c86f02b621ca688c255023e33a2687c41d01ba041a686c2550b0e14342fc4d0b80120532684c5070aad29de1268a769a0f0dfc2d0857d1989308e20d8c229a0b135464b4d038596226a680c3e501f933fe1ed89e8993b012c64e4cfd9112012447e4cfb91122494071895899f3063411c4cf79612132467ac4850c190546249805102a133ce1378bf283af075c11c4b7780922dda678c04b01c12dc60258b7099df01340a94ced858a12a2675c27f14f131ee2818c7a99d3024c0ca4ce794f60882672c3f9065617ca671c003029933865b78a87029a01541da4cdf825e034c0f64abd883e0a0c55e4cdd846e079266dc2430be133662dd860c99af160c6144cd589161722669c1170331333628481988a670a0429981b10926324a55ecabd199a324a668c50515cd2f9e2098be6869b0f941f6834c998f142458c4c8d82fa08e25a3c099191929c62c98bd0837f06fc53c418987fa09340c480f08c8f02a46634095818a0252316cb47020d06265428a7081f70624323862c80f303ec04c8078999f030c062800e9643095411b81d703292af65908abd00a20cfa5afc43d16bd33365d18abd00aa041a665c0d301d533262878472998f029c0074cc5838215c2661c2650519) (ReplayFast.packedGroup 6 0x34a2749c35d0a4a1d2a748c3650a3e1d2a576caed1b3d3a3e1b28ddc9b2f365c63b4571892215c271ac46d0545160e27f8dd48ae30b0c56d8053067d08ce5e48b2704b2160c1f283e309fe13cc71a868d046615c4303852b18793a362d585a10891183613e85b30c193a2e1bf8cc489bf149c26f44c5898a086a6d5c41d187e041a230c46108be36aa640c4e919013a262708c469c7714ac71d49838702035c06189829b8f2f441d283ad14551a6e1fa8dc70d35319e20f8aea8a5f14bc6aa434384be10241a1897f0066319c15584691b553a1e0148c009d0b030442d4cf599ea131a153c2bb057a10f400182a6975f0a941518003175d3a0e21f83249d03321c6244e7f83560812727c3ff1c9d39f62738c589cf709f462e413983d204e26b5c0f51ad6032a0c5c18b03b139e632381069cef0d743a94db1878e36c26a6c179045e070c0cb8a8d005a003a063c02b1a9a031a5f0c339194d1b061fa86c117c12b862928ae09ceb142454d4e7384ce2bc2738c23f1b692bae13b8253080a2baa737c21500e534e64de81e912d520160bf80808f2300c469c45cf900a03043c8459d8ac6173c2ce418d831a04a25a4c0431691219607280e910c939b611e8db49b7b10541614c2d878e2bea4bac975185a26fc0ac88b6985b057c0ad88748d3b13a41b283f50d3903ee04480fb189130ae6158c2d148e0b944574bff882a0f3c63943f987f209a45ff4bf7954636f25b7cbf716de181a60ec55d09aa157a115c1c3183905de0bb822a9cd7016455c46a987ea15dc354869a9b57097c6d54e41800e000c0704c8184963202702ce05188137b61208afa9b730bec6dc44f185ae37b2226c44d09e1340e16e8d02977710747204b8589fa2eea0edc2fb170903de0ed80f700e531be63d8c6e83e309e40f84035994e00d23a4c2330e9139a620d8e3f0c11399e20d825304ee2bae5758ae88b4f09dc2d34e6587ea1ee2644c1791911398e14082389cc309a4540408b8032022c0894e5f87f62d4a72ec265081a2bc2703c25d1c0d396e668825f021d396620084369caf078c10e4e5584b23212729c38517b93816314868118d5306660c843694fb31f453e4c8b882e31ca2f8c243191617c26e3ca9f1b8d336e1fa8cda9a8710146a149a38bc22f424bfc4091c091ab614586ad0bad221e4bf89a302b2221a5d9c2dd176532c61b88cb09ca31964711492980da05ca42dc85b125224c416f892692530b34169892890b7216c42c82c710b9393e1b584369a8f09146a344a988f612a271ece3d0449137e2798e4f0c160f8c1f585fd0462137a727c22d046a17f41f384de9c7716dc71d4e4d86be0d5a725c48716991d1e1b083650e8d13ae27586fb0dfe139c3814e4995462b72723cded11151d8e1ae87629c8b191c0da491d8012000c04d4919923a24141c589189c870efc2134aeb95d61822720c38101ae0eca71fc5b70b621122635c3bf18d538f6576842697e709a45f986191c452c16678800716092ffe1218bfe81e309040788e229c77106c3034e3984d208f41fe8d469c6f09642fd4c5d882e10043048aeb0c1504e600a81590076317409c418d831a064411c4e358bf60f8c346860895d7122c5754e3380a60af2718c4d5091a1122717c3d3097e17aa716c4c10ab929d653a8e008bff17145c885be868700bc1a182ab08da17fa30ec2bf08860c920b4c033105104de244816919dd019634c861d00c900fe0d1803f026d25ee4bd86589c570ff45a94831891e06ac29e47ef90621fba6dcc04f16ad2b060148b048f67066c0cb807715811a1e343898c8f4b36e43d247b18f660efc3d84e2984d20a1a713c241198538661fa8e189c4b105c30344a388a2128a711c2411a39388613e860a9c3f107c5744605881e18126fec3c71bf9148613785209adb23f46b689f495bb09cc54a46b995ba2f821dec69b077a1ae270ec2d105d6222a6e1cdc3131936fe06580fc871f283c6df8a2686ab0e3c1aa4e1b84da2b826fecdfd188112a6254868f026930b66168c2a9823090c6084e1984862bea212c3f70849385e1df8afa9c2b0b644464d979b2e1a02709c35d0851384614185a6884b1094550caa11881383e14982389c1b14146054e0b84ba141c2fc4e098a0e306a703c50718f12a0e1348a829c0b097c07e4d81880a2f22541c23d1b0103c654180f09c07283c19688f29c03090c6614dff897e157a6fecaa107b937ee134860295bb2b742114df9880237de20b843692ab25544e74979882a0ec2473c9d312f2061c4734b0f84e62c3a6fac2c905aa286a6f9c9d105c2270a6f8c401082a10da6f7c2cb138d368e6d182d705da0b8c4ff4ded85920b544484deb85c2227a217c433085e0fba6dfc2cd115d340e1728d0299bb095408b8cdd14fd33966df8c4896f702ec53b49e7849a18a43598ce50d5525564f3839112a9128e34582dd094507d60fa8b7a9b7303043bb41ef83de36e269ec24b09d20fd42f94a99880234f2540c24d150231623f8c30b00e1116e22d8a990fe136ce026806a895701142554bbf80622efa418c5230a4a20c2278c4d30a8213c257ec3f51b651fc62e88afc80cb004c03247ef8fe2147c3f74de987462f626f3c47106d62b926f2c16b00e1011e02381369bc700a41524de180120c92559c36f013a23aa41cc36909ce2aca275c4eb1072))) (q (q (ReplayFast.packedGroup 6 0xd363a0873b0e7e1c5c39a840f048d030e0328d9b0776096c06180fd07ca0f8c07f89830772339c15cc593015d030e06180c500ca366c1dd80ff083a040c32380af0b260ee41bf8ec71b3602bc2c980c5009201440eb876103a60ae421e84af0556125c18b851d06b22b7c3a587e48573301c131ccd30441075e0de820483a7366c05787610e56165c13683b715bd02be3b08dfb1b761c2a032c3e100c902b628784fd089101960e980af00ca345c75480ad03ae2d1c75282bf088a10f42d58ebe83af02b41e2809900ca02bc0e987610b0a10745a384210746041c131827f0d4e2b7a056c09900ca345c05781d31d521d845a38ea507a2075c0568ebd075a2b4c0128c430b0a1cdc2f2831d06b22bf4736872083af0f441598b471d4a345c20e8099080e096c08382351d823aec0ce83a70b422e14224811b0435074e05780651a2e10745a38099080e096c04a80c31d7a39e40838a87046a098c3528ccf05720ad40e98d071da20aa422484fd069a2e120e9c3c50b0a10843b083db1202180c56f89bd1a72068c38440af968e16f40328d17083a1b043738d69015e074c04c840704b616141e287610a2202b475e810116fa2b4c018823902f2075a373c0650d8216f40e98b470132101c12d83bb1d4a16145b387610a2202b475e8b9f00623aac0ebcccd03ad144620e8421020e098c301859318560ee20e9cb471a2e10741e88d69015e026412d8511015a3af408081d28a232d1c75283d11a2e107404c825b0a220ec41508ec106991b8621083da8d83019468b85bd1d5118ee6a587068b7b01945a38099199116161fa875e8a2310746df83b089671d0439f873d0e4a1b0438b41d788421d1c1bc8a27115e283c16687ee80cb2d1c032863a83a7323425c8ec280cb108408181d307c201920e9cb470186025412d81d680cb2d1c0ef8b470186108404a841d01fe39e40818099080e096c03281d30966333c58f83230a121442259c10301fe01940e98b470186025420e8e790092014410b84b30dde1b8437286e71cca14941b0874a896721bc2f485df0769074e6838b4707a20ed42d581d280cb2d1c06180950132096c2c2841d01fe040c050804900a2352403285bd06fe0ee42da822080cb2d1c5aa8157083a35241628099046e32cc0cc84bd096632ac1bf83b104520c3401c89e119fa23ac4c080651395075e02981d7162e32ba2dec0990b7a0ed41d882211dae143c14f834c8b7b01445a38099080e1d0c1cc8b85044216f422481e30a1e0a7c239830d06911d0e59087429a932d1c04c840708420f6c6a483b0999310744c180951d7a041c11a825b03be06520ebc095168e0264203825b00a6333c58b832303ae0674284850f09fa1124159851186f214422c2cb170329074e0e9825b191a32ac25c8585199135261f68d490a230d1c288834a9daf06f42de8caa8d8b016c362831699cf39e46748ce69dab031412d805305662c5c65781d7180e0672619ce7919d2047c525c071006d1fbe29c87ef149500d612d8c3300693b4e2ee81e49da308d409081949c2b096c0628b17164208e2617cc2f1a0638544fd4ecf84d21f9613787e49a23341c1598d110b0a07546554d11823e096c0f282371a213b3606e8c3f162e0202765c98301ba3b260628ec7962e2d5275cc08d1d713b1606f821c9b7f0f941c08dbe9d872b4c0128318897312c425c84489cf309fc73c463b96ea05e40818b4704b618ec0bc8b4704b635aa615c3ed07022b4c1a683470a120de2353cea516ce0afc561843d179a1a9c1bc8c2b0fdd2dd67528d5b16e93b0628784fd1d1a0ecc1da837f1d7f163c6214d49999a0de2621c5eb1a92086a5c2cc4317093af606e80ff187e2c5c3524ebb883a2eec1d98ad306993ae60498c3e901b09a46cf828d047a3a444064eb587723ad41d94ce982f233a275bc381083a2eec1dc8eb587a22aec5e28a949d630ee475883b097bb10740538bdd0c8d3ace049897f804a25fa0a2c2b9028a125a5bacb7501953ac61dd8eaf8b2637ea741c00d17bb0e045ee4ce984b633a26b1c17904fe10742048c291d5e358c2b481c7001a0e042c68e8307dd167e046859e9d5f096c0bc827915aa30a46058ead8a1a1632424c3c710910d3e027834e9d5705e40ca4ea98eba1d843af87190d821caa55ac42114d907e60fc8ab483eb07d456a8ea7989606c2752c00b0006032a6bbcc4b0ab502ce05981ae8d1b35dc3464ea3838608122cfc093001d142e04f8bd10a16167a6bfcd77013e2f442cfc59f19212a7e28684fb089129b64208d7e8d432a440e4456f87de15bc1c2461387ea10a454f8c088af315e43508612822f045c53646199b3e18645f34df786e237da65bc0e514a5059e1288179156e2b740b3848903ea32da5d6c27f020d06fe13f850904aa05e463d8bad195e025c0df4ea187fe0dac6fbc3d31bed3a7e189849119413a7621a88b49d3710d450a4e998386191a74bc40d1ce539161358a729c4b05e412d827f18f632bc68881bf989606fc7224ccd8132333234ec24b0d39353654f8dd08d530f1c35445ff995e17fa41ccc8d0402356c0e44247848e20e2694c50915ed17b62b985ec8b4b301c6a644ef8b4a389207dc4ef01f502ce0598d288c5f09a411f862f17cd3a566d7828e95df2bbc7094d2980aa0382593c48b1696317c29b8b27037a) (ReplayFast.packedGroup 6 0x10341ab473b862e2b940b947258a7209dc0db821f02fa3412385c2771cd116f613b85270b7a39a2373c29303151b864cd815b13b516f655e85aa8b4b008c2de427184e22b520dbc53918be06da0a3c1470b4a08e20e9c17904a2074a2d2c1c502921692362c7bb18721eaa360c45f1a6d1a9e159848507690f8e1f18b3c8d4308dc05c8b168c77106c66c44d780fa135a268c44109a118d668b8ce31b550dfe1bf85c08457167c07a80d981b208aa0aac1731bbe05522dec16b163516ae08d81728b2f03fc75a452184a205e4107821504e60edc20e8219075a165c07f85211d6a34a46b381d39536074c0cb4597883a09cc5878bf7020d148607f852107610eb61288179042a09cc1db841d0b4e165c07f8eb5076216ac65d8a8f18ca0eb40cb8007025516be00680071ab636aa2d0c9a513da056c4c045979a2e12c22aacba5032914de21e8b9a8a432f14724451188821114265450d923a2d5a262c049176d12ce2ae8c1d0a7912c61398251156e2c3c2588a91151e199458844b184e605e46928ab700161a82203c19503362efa1e8cd1516b9066e0cd846b03290ede6ab8238875b3a346b98c8c874f042401841cf8376073a1ccc2ed05c222321b9c31300520c6a1a2c41b18490d0e1f2834486330994133870880a30d7402842638922121418d425d9c461fd211ac3650e39075e12e83e506fe17ec75685fc83a700b458c41c98ec21d6c290870c833b05bc0cc4031806236420a7c6d701821c6207cc36506ba1d3a057c1791cc501e602d86c5029e10f4155403181f207240188065015e030c0ce807904c5067601881c901f206740578bd10186389455e8065067e0d3429f825b030a027c4de85271c7e112c0908b1f1326327402988b5145618d45e58a3f0aa2294a057c0f9015d072601881d703a601e620d8bd1013e0e6403c40fd8b6203f40e48c8d1c7d075e0ce803103a603d407c8bd10b760d344b5821d127e260c2cf80e3193a22d20e9c031033a03e45e885b70b760a0c20d809f043a260c67385371696323a0cec031033a03e403280df1d72098c762419d833a037406f80d700620a0c07c8ec90439067607c834d006210845a3837701fe2f446e383a51202040e1a98a3e81fb10f4220843f03922c0207cce110061031626c8d5c815f02bc01840c38506106c66c85bb1a2e082406f868503ad02be557821c81032094413880080cb0a0c27b85031cd100c6018876080a30f1c3a8403180ca00c4040805101860d0c07c899d1b36103c21080af018a197433d842918ee1d8a07cc3bb081236dc683850d09f60f1454f8e8d09620acc18c83b5042e3acc5c040c584d23a446e4871c818702040328d9b1b5e31c2057ce910e9d01461a680651b3631c4344861b0cfe29bc01880511ac6030a028c08100ca260c6cd8dfb0b2609a456f825b015e30e43958d1704f6037c53d8c8503ae34ec0288b16815f1d441db8e251d261c3a040c0650e6a103c018899d0e7631dc33f8a6f0ce62fd43928d170142147c72640318ec200c4032873710760f143af8aed18e100c60188760806b0d743a640318ebe1cdc01a83d104b609a404080af0b5e345c62280df17760f945b280530b3e36fc07e8d3b006205e4744819c815f020439b82690ebe00d41e880af04860a2c32c86b319b615cc26285ea815f1cdc134840f015e1d7a046c25b047232340bc853c81031d7c39b8035011a0314040408d8ebe1cdc01a808d018b09a420780af8b263082040c3d1010204041e880811d722eec20e825b1d9603f41f283e7075e344476640819776107412d8107076a30c40498235056a167c07e8081199d02364c183d104b6040c07f83b50126014c2cf8e1501f900d601a80650119024e1f28bb0811b20ec68b834d0ec2103c21386890c36023439e876f1c021cba046cc390e4a367c398403588420d3404983db01f201941a6842101260f6c07f841d011a014c12d8983006a167c50a88f7015e00140628c33015502be41d834d08420f6c07f80530c8e2c5c1b98abb015e321451f8d3918c1024e1a6809303a603e628d80f914b9074e07f841d1306074c6738d3a83a70234029806510760d344c1859f012603fc081841d04b6191c58b80af190a164c0e983b31daa3402049c0930573146c3ae86b113ed030e39b8be70c75024e04680531306167c081808d05fe0bc4049811f018a00da049c06510760d344c1808d05ee0bf41d182b3083a014c12d8e79162e32bc642876103a61cdc60387eb0aaa147456f408d811a019412d80930571023637080c3011a019415ccd9b069a146c3b0821d14ba037c35883b51d5e1cf2061c08d00ca096c049c0c3012601946cd834d1d720ed44c1864705710d361e3875c8187366c20e80ff13060ec41da83e50b2603f40628647015e362c424870d1d261d32046c0650186024c75c808d01ea0eec6cd8761081e109c344861b083a0d341dc83810c8e1cdc134863b0a4a2b7a1a6c7610776164c1cc80af1bf6191c25684b2811b030c046809300ca366c1dd810301fe260c323800f015e0124028859303ae074c11084c31965030e0328d9b04b6030c07e83e507c603fc3b08eb10e6d03e6358875c81870eec0328d9b01861d8420784270d12186c12d80f9083a0e9c0bc834d151a13dc7418d6a869b1d840328d9b101a0d321d3c0c316e9)) (q (ReplayFast.packedGroup 6 0x2d7215cc17917b50a4e2288bb2850f1204335425d85c2116a0efc26704d21c4a0b3c4df04b2021461d83e50bf213fc61e8e3f198904861fb8dec806300d40184091847a2bea043c3c715bd021612c8c3b0bf500063558c59010e021427284ed000100c604887f30122048439b8031081a059c1fa82431ce5059e20682670fa608fc41d8af08123048439b803102ce02441f9840d1c261a2430d81df0486184c68e87c683bf1fe43e2829304d2372411f87e303be082c3fb416780621cdc090825d07e61034709867f0d1219cc30d81670526184c14342938f8a34cc3f4425d80621cdc09083f3081a09747098243047e19fc34486730c36059c53387cc850f38043df425d84ce0fcc2068aee83bf0f1c6e7412183be1cdc018812104ba1fd43e0823f1b4236d212ec83d0c5e1bea090c12107e6097401881df0e6e103470986890c361c4c1348dc9050e39c466b87bc850f1cdc0ef81210e260fcc2068e130d12186c134828700621cdc6d887c2824300c40ef87370123099c1f9840d1d26384c344861b1b9206243e481210416024212ec1df0e6e0a4c15c8781081a0fdc21486890c36097215cc03105721dec3178794857309041fb8e968527077c39b803107e60a4c2068e130d021a24314861b05721de471487828573312471187c68527099c1f9840d1d26384c344861b05260a1c3bf429384ce090414541df819236420b3c41d19b2345c28e816683af09642c385f8839309bc5704189847e2c1a0b3c0a106ad05361e3840f0d7104866d887e0812f0324087409194ce1f3a03ccc490de1015620686128047008c4bf405180620154128817900a20f8403c820d041e081c04c859e80f301441f0803100aa09cc0bc8121068a322473a8509012e024464b841d187e36ac73c807904e614842f08eb68243014401880550842075c090821307721552090c03100aa01440eb83e102990146018805504a209cc0bc81c900a2083c10684fd0212074c28181f480a301540e4834500620944139817903be014463d821303b2325c657849309fa3aac70384e1189603fc041883b15ba059c551855d076a0d641dd83dd0ec21a04090866f065d0146018805503920d140ef80510212074c2838079831201e2028c21f04e6094455b8b0f0a3a101c0b08e0700a1077e02a81c9006209441398179042a0edc0ef8273083a04242cb8d6703a5077e02a8031043209cc0bc8d0f1a49066e12882730c12066c05741d784a209cc0bc85a7042a08641db84b104e610741d685e10b2d051e0bc81468313374c1a6875d029e30e4358873103121b3a028c83b00f2103c02884291c361a040a8c7310d7a1b3a028c05106ba04820a6c34d04a210340848585084e1a04314814f0dae1af428741219b261d4207ec70f0e22307c38340798ee21dcc3918d310dbd015601880550212374c13a842101fa081c20e8121069a01e40a88e091c1634341f281d50afe32ac3b0814d15be180c28e85930e8234241ed8487075d054601880550212374c13a842101fa084c103863502420d3403c86e90ec2103c21386810d6633fc0a68adf0c0614742c98151095e27a4186855b13c213842848c071cee17b474541518aba155c43989e9175221ba0a6c26d0ec5048610a803081fb00c4084807300620424066c14f124901e601880550b4e03341a6842104ee106c574874f0a06169c557821f0242066403c86090dd227a41ed83a5096a0cfc5bb86e6819b00c402a841b15d21d3c281811b033212dc1098aaf04a204242de85a50b5603f203cc41b155e2dba02ac0cd07c210841bb83a703be2ee4018876d00aa345c07f8151083a081c0eb40559772338460b8c9f029a0f6c001805500f1033601880cd0526081c15c429383be0e9c14980308cc3057c4c04293852618d660b863483bf077c1f081c883bf16143b6834d074e00c40ef8b770cc2081c3928c151ada1c243878c390e2519863b68031057304242cf41df8eda00c41d386e90fca1d1c2c2834d0392077c18689e10572081c3928c1506ca198215cc51b0eba167c3588b470f22221a0efc031074e1db4374829310de0ae40ec811f03be05ec61f8cfa8fcb0d344f446e18dc226323ddc02905551db60188421019a0f841bb80f9021208547378539829e24e2066c0310b4e03320e4c42106ee03e44f040cd8a7216143b080cd06b20722066c0cd0eb51d1e21087471ac118d668b8d0b0c691d8e13787088cc31cb43b68c390ed1167e039814f0cc10e9e01883a70426167c2108073029e19841f0837701f224e2330c51b0eba1ac44a2459f843200c2287cdc50e4104e623f813889fb2adc296827302f2094427e8d17180e325c10f44fd95aa32bc10f4407828205e40b0813f1d5631e42cf8d51180d02665a38099080d0ee607f841d07c209cc0bc8251043e325c4398caf09fa143c0ca80ad18a2124c3238bbb07020ee415983da8aab09cc55b8b0f091e2f3c68c44938cc22b74611849287a305e468a83d08337084c0bc82510ada35cc6a78eab033605843308adc87a305e41e885548e9f149c38545b788420f6c41689e88b5714246a040fd84a209d42d7841d041a18242d885b7157a35cc07e80ad191a35143858d23096e16aa3a5c0690e870a8418b46e78dce21ba3a0ce0b1a1234342bf81d5095e32aa1bfc37f0769075e0eb83b886af) (q (ReplayFast.packedGroup 6 0x5e410a853319d6076464b8caf032a084c1bb80f90e922e5c54f891d01fa054c37040a38046053400082770146387c5938bd08147008c0a6800107e61d5c1df840b084e1a0c30b86270d021acc33f864d0146034c1098bd101fa164c0f680ed042a02f207ec6ed0dd639f436340a38d9e1cc473e872c8003107c1f98757077e102c21386830c2e189c34086b30c5219fc33a864d0ce608546348ae904262f4428e848b0b262cc42e28e0b0ac2028c06981ed01da0e4c1ca803b06fa120405e86ed00021b1a05ec12f02ba361438740a38d9e1cc4384872f0dc629dc6c28357017a12740518000817f1cdc0e980bf021207241df840b04a20534634841f01f203f46bf819b043d03f61f9842703aa1a0205fc109004605340e98757077e094421080bf17a201cc0a7893f07ae176c34684fb0bf102fe1f983bf0816109c34086b30c5219fc326841f017e03f41a28c41043229e436586cf0d8e164c66f40fd8e421c7473e86cc817f0fcc1df840b084e1a0c30b86270d021acc314867f0cea193429f8bd10b2635f41df840b068a087c07e87150e421c7c366815701a607b46078ccb1b0a02fc0768395007604c42ba861e83a71cdc103814d0046074c08487570e2e0d542d4873c86ab1a6c064873e83a705340118757077e10842d481d2868b310436d869b0db90c7e24585fe829b008c0a6875705230fcc143c40b077e38f2138cce90c8e0ae20a6c14d0e6d091e37b8c490da105363b08109029905462cd8676829b05440e4814d07e6103c1df84270d02091c1f9840f077e109c33f8a6f17ca1b3c3648253041a1b1c10386cd17be3562123c62903e3312437e4151829a07241df840f07e6109c34086b302a207c427686c883e318a44f38c490e0505460e483f3081e0efc213867f14de2f940a683f3084e1a04314841b080e081c258414d83920fcc0a8814d06d21b64635867f0d0229bc3148be50d8607c4396414d8392054420783bf07e6108c33f8a6f17ca19cc3408247029a1cb2123c40f077e0fcc211867f0ce629bc3408207048e10940a686d8848f053438e41f1840e1c720eac2870db21b7412386cc82a30d740e483bf004610840a881d51c16103c1df83f3084619fc5378be503e2179c4f441f1877e10842e183d714be165440c41d5841e081c0e9c3d700e6053c49f41518392103c1df83f3084619fc5378be50d0209440e98151081e0efc1f984230cfe29bc5f283bf081e1c243678cf3084a1cbc10a871483a709440ea817904e2074c2818c071896052456e41d382f209440e981f0850f109435e872083ab083c20781c9077e0fcc21186810cfe29bc3598207077e103c07e8cf30db6109438f41c980461d5a0a6c31f0a3e0d54300411d8f5e165440840358d861ffa018c6810c5200c436a402380461d32018c6c3100d008e0a68023068a03e2011c14d0062309c018814d006a0a140e481d5023a0a1c0118d16850f0fcc6d8823f1cba1cba08ec4dd050e00d2011c25f081209fc31d8531035206ac5ee8b9115aa008c1118c9108c20472143c05107e636c474a87dc83ab108468f80348393108426e805106ee145c2758a48806b053401a80c9006a014408484da806b10840a684dd06ee014404e8035014223cc0ea80890da2313c0e48dd083ab1b2414883c70dee0f740e4c1d51c3d00d6028809d09ba10841bb814d0062043c19f81c91c3e14c45e8870b074a11b451f8e03078e00d4338879883930a1c0e483c707ba1a0431486b3189213b660486dc850f1b2420682870d021acc3818e7d0dfd047608e81728393103430981c90f3d13760a68345868a00c226dc4931a9a1cf20a6c4db02990a3e32e867b051d136e2068daf050d0ed611f823d0de505361ae814c819b01cc066414d89ca014404e814d09b6137420783b489bb0fcc26e842889b701443ed805107e6103c21486810c521f441f9821509610536028809d09b613b41da83f3081e10a4340862918921b6c0a686ce89db1f6c1f986f5029a1c02258c4b10d91136e27284da836303140d8832489cb042439b44db881a0fcc21484db09bb1a043148c490dad136e1f984290d0218a4210810f040e01443be83f309631b0c379446d88d211b46ea4493992a1cfa22dc279162501e62968078836306040d843b9827a1a7c5ed41c98fbe365c42640558a461a72018c74d06ba00c201ac3c70fb100c6028803500621c4402a86f0806300d41dc80310b4e01440e4877300aa1c12203c3dd0d0218a4203441b8dea2bcc398440798922bcc36e43b98772042401843b980a200d41dc89e9078e1c043b78ce50db50ee620e803104ea0eec1ee867f0ce60ee457486090a3a0e9419f80a106ad0ee61dd83dd0cfe0ede5378be70ec1075633f851d0ce60d5a0dbc1d5064901e6257855c806b00d4018810900a206dc1f9809d076a103c21486810c52072403c86ca83930fcc0e443b591d60ebe36f80890e09075626e8238836f00c42d38051069a09dc2d78e670812027420d86090b622ba42458aaf04a606dc29381670e9e30f46b9858304722cdc64d833f074a23dc52c832d142906de20d82770c122ba424585a704a606dc5a584db1baa08e40ea8bc68133096c04c418d88d60632143c3f31c250116022828686af0d741ab41cf848a073a1d6c40d1d1d0e9e0288756865f0bd458140498092) (ReplayFast.packedGroup 6 0x33fa06ec3c70036072c04380230212081c109834d04fe108468c80dd1a4a05fc6d5812301e60f6c0e1810281e7072c04380230426081c091807902a6072c04381b300460a840288dcd02461e6c1a6840d084e1a0434186290c4e04bc2a68349010603ca097c9e9019e0e8c6b2831682470db42db40f3806e1b5a061c3610e4d00de35580f30e05006e0e4842114da00dc00d83c7049e04241d381cb010e09fc1ac81e3014e02a4109812f182a030c29881a917461c2c6c7812308420de41a6808513d20c34187886e825f0d341ee86810d6606243ad812f0a3e08ca0f1c01b078e04240e58087042609fc68c83a70fca345c1ac842107760f6c1d2830d17a210340f186fd0eb63774250884683c71e6c20340858f721ed41d687a280830c6c1b98d1a8037006c01bc9e106ca1d6a00dc1cb010e0f1c202824f064e09fc210801b006e0de416285fb1836161c2bf84f906720cf422483df08ea0acc6d58011069a28544808a2b00820ac414b866c806f072c043827f003634641e38405049e0e6c1998ae6803710840e5808706f20b1405483c7040e1014633841d064e00dc1a68c1b09f20ce419e80ff010a285447b896b03c611d4159801b14a628ac255829883c71a9c562837f076100de21081cb010e0de4202824f083a0c0c18785fb18360ccc19e8d210c8e078c0f08036880f1b143db43e1835e2a44547848d173904ee312813a820724040818a2a87bf05fc35243c78396021c21087570046043c1dbc27f13060254323808f1b550ed6220843d0b910a46280855e851f13d4215428d9b9a0002137c25919a1021e38680870e3105f664c817d107102fe1df89e8812f25644eb839113f1021e0438097017e08540288ab480ab1b7436480550db102fe000841f15d6027c28e823317a2027c2458215049e149c10380bf0b6238fc27a85b704cf0db465f40bf89160a0c05f42338eb61bf434e875e812f025c39b414d8b321cca07ec5950f0d021e07e80970e6e08540a68109010d067e2ca859b0e5d021e13785250db6374c04341898db21b7469e86c8829b04243ce412f8d66212c1fb824d0be61f6c27488448243166440e40fd812e1d84292826f07ee2b7c1a682150e6d02f611980bc812f1c3407e812f012e1c7c2068267078e0484366814d01921c8a0a6c0010c5e1bcc1d3819f0ae60a42098c3f507ee1e12097c0fd012e04bc098834d029a1d6c1b28db0829b1c043b4818906ca361a098c0bd0dfa18bc3b0412f87c2000207ec09701fa04bc0288757081616140a6412f80a221043ab840b04ce38643b740fd81fa360c133840d0b0a30b207ecd8304ce1dbc1fa840d069a2bea04bc001025e101404b8bc90e0d025e09780fd000210241f08267050a10841da828d0cae29bc30280970e4504be07e875f025e1c1c09886f1074e0f7c105870882630fd45fe820b063104be1fa828f15a103f61db80fd025e082c38e412f80020a142108e5b04161c8207ec3b701fa1dac204871c81fb101c18c87110e6204c43b98e1117a21d5c2c980d3025e19fc344864d0c3603f2097c585025d04c609883a70c5e1c0a204cd810001101e00082850842396a1dbc3b7080e082c3834407876e16a4568865714de2f9c1058722876f0edc708875707e70fd414343b78fd60edc121828b0cae29bc3998be70fcd0ede1f983b704ca090c1fa85cb1c02311c2f8865708aa29bc389840f14d2301423e84d30ac615e21dbce01076e195a1f9ce110eae0f7e205826504860fd470b43d7830a27c46068d58877327b41cccd6f111109261c98248872b08bc59f439387260e640f5439385b60b9c174889086fb229c6ca82d51135092612488a482cf32f46e041519b12219448280e710ad02f60a88259013e059c29580bc8387070c15f429187860a421b4c181152d0d765b4860c86af0c8c00743558af62b8a1a2c27907710a462ca85d519e5059e71d816684e3096462e426d8a06157a123c5b90b15087e1b88d3e83e315fc61e41d583aa0aea0f6c52b09dd07ae5038a3b05c6229a0ebc22308b608820eace330385074e6d28da31c8d070e2468abb036502f65e880bd0b8903ae07586c2800300043a6419b813a237a0cac0af038609c20a8c4df013e2f4429585b30b7230f40eb414d878e38f2098c3bf081e09b42cd803507be180a018cd9b006100d65f280d302a100c601a80310002042441040318f5a00c401ac00100460a1c41b40318f5a0724097867f14de00c40008035042a208c5f2820b101d00d60e4812f0d0218a433f8a6f0062000401a87930d8620245f2820f0ff500c600081c900621cd409786830c2e189c33f864d14de0efc098883f040e205c069859901da07b42eb815d04261ea2098cbe5040e1ca201ac0350f1900c6018812e81d7030407540bd813e149c6348bd1050615942b68e0b0472060c64d80bc825f102c721400180020a440e440fd83d6330a059c283016502fe2ff807b030602f6652833e816702cc19f40a381a63912000c001029a008c05e8757077e02fc06483f30eae102c05140bf87e6102c1df84270d0218a412340bd800205341f981c908160efc21386810c5202f406481f10dad02f608481c9077e102c1ae84070df9028e21386810d66124a000c1d3017e1cdc084814d04ee09541f9802308421d5c20583bf084e1a0435980010146))))) (q (q (q (ReplayFast.packedGroup 6 0xb404d40a38a06028a097cd55057204f40bc8077123a353c58c8c5b0f66046408bcb8308be05ca088c1790a262a32084cb9d036903ae22f8b82817f039c4ac40af88ca058a048c117198e29fa043c2810c7616ec73f40558492072402a81eb05be284202ac2eb1b4d0146000875880632a0c3b24023833e053200dc7390003006c38c80870122000405780550ebe0fdc20783bf074e008c62086290c621a0435d842918b20d642708dff0789008e62086310d76316437e84e90eb5000602880af04a608640488001077e0e9c107803100e602fc01184050bf615cc62080c10c56192c0e787cb02221eaa05fc3bf074e10843d880c102221f52000c05104a602bc10c809100620efc0008ae7074e13843be83d70eed02be1a6809180aa103c04383f71542109a043c0310dad01466c880318062006c38c403181d602bc2728055081e08f4534851d04d20a140288031010e02fc3af83c5188e0db425f809081f309fc06d814903723a6410240eb80a200c470680ae817f0d3404340af80aa13946a5865714de34b43ad40a382f209e456a8c4b04f2051c54a409189c21562043c7370b0a024202ac76100a3028c0288c69010d014600d80a30e3a015402880a3021203e2028c0af0002142c02880a30e3e08d46d840518146014440040af810e028e02a80af019202fc0758c691c2216a45e887570b260fcc05140eb81d6042405f83f50dfa32043ad40eb817e032407540a386321c443988dc90ca2028a084c0c9074e02fc2c2828681d71dac2c28e94817f014439b40af80a2108408780c90eba1d7c53886a880ab3644028c05502ee014407580bf042a02ba075cd7f015d02fe05f80eb02ee015411a841f02f2014412882770eae102c0978109043229e404f81310402177c0d583d108520ee434087a70d7a1dd2097c10900aa03ac0bb80bf046a094409740af84a202bc0bc853303f22f42097c0510eae102c09884290d021c8435e812e82ef05dc00d80eb017e1c7407cc6f3075a1c82075c41f039602fc21080eb15d6032407c837700e614e2075c0eb074e042470286d681d702fc0be85a7021216a43ab80eb1c0a1b241d686dc82fb05f4380876f075a1da20bec109031205f41b281ba831308dc3b5405580aa05de633800080ab021c20f81c3017e09dc02a85a7021216a453c8af50eae081c2c98e050d9e09ac0698a730c9e1acc0c4825102ed015612280bf010e093c1d3810902fa095c02a86ca84af310469886310e021aec69e424f9c0a1a6c08486da848b021c05f876b046e1dbc2d381090eae381436e423782121b741b28dfc8377353460f417d8db234c43b44177883e05f205fc10902ee169c3ab89a3017d05de1468c69010e2f442c981770db61aa436e417798d2021c1228e050eae0e9c5578c41085a08dc39781bb0e1e1c041358176846f021c2068c748223094c0e5818517be0444484414d829a1dc2119cd7b040108961bb8379015a11ca075c6d901d61cb2103c70901d61b2a101c4b7052103ae1fb83bf01d507d60fa8800823b04744158599102507d6060878e81d7034c07541d38ae22f4204cc0990f4216643c4403b9d9e1fb41358812802b005401d419584b6065201ac411006904761c3811c83930eec1c941c38396021a0dfc27903e9060647489e4825f374c20586cd0db60ef436e40fd875e1d52061c6df0d9a1b4454186da816712445a640998b3603f201dc03b02b218f40994097885614d204acda503a6368c2788dea810b05e408b84f718dd006e00d8000806f0b4c514401b8036085c00d820b0396021c04281bf042a108401b80711a5e12fc1b680f315ee01e42be8d0717aa33bc678810f012a025c0358e79009e0fa466285e10b421ec408140378396021c2108181076e1d5c01b83d5017d00de0c080950396021c1db801b041602140df8d8118d212fc57b8c1302a61d5c20584211cca1ec4213867f14de00da04bc09504ae06fc09780990a021562047c3e517f5021600d8217011e072c043809f003636040c08257012a026400d8bd10396021c2ef8e110166025c6758084813309fc05380a90352363a04bcbd1067e32a410183b8811f006c10581cb010e06041db875700360efc04785e913d1023e00d8d81042a085c0c081cb010e0edc3ab8097077e072404a827f011e346c0a983b9034e076204bc1790131023e0c081c30396021c04783b70eae025400d8217042a36041df80c3198207240a98b81009e35f404b41c9881639940e484268187006c0e5808703020edc3ab81c3012a095c10b827f084207445d3812918261994220843d076a17ac1ea820707c6041c0618b711b51081e17b853503662f3c04b41e394c628cc1c8896e83931a2430d82250dc9070e0e58087076e1d5c00d85e7017d060600d82151b21054e4f68661111104be05380a91982085c094412393c234ac47e40f386da01e427a82671aed03760c081b480b704fc033805a8037006c1c38ab481871a541f081b2816708dc0de80b2806f1b8c5f286ee80371d5c1e3801b004637340e58087021231a4210879b040e0d34079803707b6030c51f40378036072c04383c7049e04240118dcd01ba03cc028834d00f2048c4f4879b081a109c34086b30c520c1c36b803701060d242708c590ebd048e13f855d0abe06a465784f481e70d34011842106da) (ReplayFast.packedGroup 6 0x106406e8ca31aa506ee2f38b8f09fe13cc10884010bf608b411783d31a86329c2a48c2900e6050c08d8bef0376071405485cf039204b42478c5306aa14f2096c173025a390448241c9902a034c3ab41c58cfa0b040b98003025906ee10881ba83871d5c3108b0501a6232a0ddc3d3098a050c08d84010bce17ec1168b050832041a0dcc96512ba0b2c4b041b585ba249a0c8c0710151050e02884350a9e302c028836f17de0dc45598621080217f411681b50b020a8c2a8814316da2f1455c841500ae041a0a1c1911be6050a0dac54f033f302c6ea8b8f021d04be134812e81bb0c9426c80dc832f01ac038804f062506560ad8b23030e18dc34b844c83230ab46fa8142831f014c5c641178826029a089c07f047104461198238806f04440898037022e22720c4ca6513e6150c4ef40d981b20b74168895a82fb06bc1b481b281d305f407480e510a505f646580e710a105de26a8c4d0a79058e22e8114829b202c0608796826b04d4493893505c224ca0a4c6d70e9a022437e4135826a24ec164892c826b0b5409a414781ce0bb407489068287278c6f789ce828325644f480e5124904d6165892a826704cc09a8a45058e286209ac2d105962832099ca2514020b745184131981a292a097c23f12f60a2a08dc415079e396208cc96f117a038c4a1411782260b444584113822200dc17382cf113d00de17582e9006d04461be8d9505da0b5c510410585fe1afa077c1e5037a0882075c307099d02a60548c2f1a06387206cc96512c60b1c4af40cb96a2015c61a40a9985e02a416f82c7113d02a644882d313fd029e134828881370e040654097880238da046cb2d067e021e57c80571572324a022c9f10a8e27b2021c43d0a2900c655f8096805f118c234855e80570c2c585400180020f2a00fcca1056a0c4a00dc18502ae04f415c8d55003600ac0888031058a02a40218045011a00bc0cc81730a6e2e0c233830f060a0bec220822501362e0c2258537157e119c26a822f0342079c0438757003e029c06c8b15095218cc33183c31d36318c4858985132103664de838b12962a744a340a7814e12a44d8891101ca2532053c3c31455007e053801f01de27fa00fcb150c66198c06c838b003e241a06cca1118c6263a00fc38b003e257a053c913129e03944dc402f8062011415c8d55027a006c01580a90222084408d809b072a00bc323409b814e036a046cd55003600ac075816d0331011615c8d55018a006c015813d006202a4021864706ee02c42174043827a355400d802b006202a4088821104b605e453f82b9014e191c06d8395008a023408d8042808b355400d802b022204f401880a90572029c06d8395091608bc162825b02f229fc0ab81850342079c0b8816b033213545c18467157e112c23480870ae201cc04d8045131a281c52181cd126d01164be801d022618cc31c8667008a03bc34c8b1511c901164af89ab008a27fa04dc09b01b2261c0828971026a18fc552868b11c1041659c847912e5036600e81130c6618e429d866701b211ec23c89ad0d16238a06cc135135a1a2c475409b931a0074089809b0c6502a608c8069011900c600d8d55005600c424186c10422131a018c01b005635540888031057204f40548191028624a2054c01b0332046c0158d55022200c412d817914fe0ae409e8211014e191c06d8395008701cc017403180620ae46aa801b0056061408c8199027a2e0c22f8173004a11a4225846709aa14dc0088bc502ae06840f380ff015203640828987022618cc29d89ad02662f4c021895a820b2a7414d86630a76041458a8976820b03bc4b98b33129103be49a8a2f039a262206cc687022618cc31c853b0cce036416382dd053a0ca447740d981b227fc4ad8b33134d03661688b2b135502a64c681130c6614ec04d80d9165602a44d440d992c2288459989ae81532cac16589b481372a744ae89a9008a27ea046c117033100c60158374805f122c5d080d9192216fa015c01b02f229fc6aa82b9027a09e429781410a5200ac6258211038a2b540468251005e13842a781910a9a029c0b98143013600c405440c382621b4a054c0ff072a16d40618756806301b40148bc5018a00c439080ff021e04141ca8ca3086220046ec8e61105d026e0b98143038a01a400780db070601cc05c403181822f14036802501fe043c0828395194616d421889190ead00be00d819902da006c0cc811904f205e46aa802b18962b5412881410a5e071404682b90abe03143238383085e043a015c5031abd006e015819504220824015820d005e1d5c085800100361d9c018871a805f00ac15c80a9045500ae15c809b04a209540c7813d1af205cc017802b0422126411d808301de04bc62b8c82825f321c09740ef8dba1b6c366857701de1e5c27386d481df08ec2f786b70c2e17642e983c30b261d5c040c0df072900ae1088b19005607d4040851b128900be6aa852f0136063c12a825104760ae403b8083027a084458c8c5b005e00ac0b9855109862f14077814702921cf40a68d310ff9053642d838f01820d6c3ff414990063a1440f4147828e1e2a077c0ef0da6051e1c7813186b61b52077c1310e4603040a38a8501dd051e060885b1066089c41a4131814604bc3148e50825f34d439040a384d238aa04dc2b900ee05e409780a3032e)) (q (ReplayFast.packedGroup 6 0xa0454981350c0d0b165298dcb14550ad667a80f5099d05e61418178849b1d4c36e80890e0508ae126822a826b120c5af84c68227044c09a41479a5a147c2a540bf90de17a405f887e828b051c0a2428791ce1f5a12bc287141d06fe0df824d84ae073c1078a02837f3a7474d81bf145508f623f823c84030804502888d039e27ea100c201041e06fc50f4201913606e445240f582e2080423184bd09760b144e2824d13b22cd415a846302e212f4162824d040227644e2887d050e0d044a980e31236117c21e834901ea2d0415f42c5858a05c425e80bf13d10b1621a84b71a4d08ae11589ce85730eac5f442b588c610fc21e824d13b221f40df89cd1b960afc6f0839c85632a041968e5e840312dc100875a855f07d44604201897a08020c7c55d031e0252077c0ef04450a8650788af041a291a14ec96503ea257a14dc29b036e072444c429b914607d4501429983de08344554297852e284c0da8a16852f08341078a508227044c1f74291986e1902117c22f0c110a3652981b1147d0a261268a15147e07d445a4277849609dc0e781d514a50a1e45781bf144d09de4518a27146610d40da8a2a84e306040e788e682230984088426b87a631ca115c87f037e271a112c22b044a06ec10389ce84cf08b45ac426386e2014211ac1ad0469096e13f84190c59095e44c81b91145094645e824f840e2262125c8b5117a073445141f183e2025a123c2470a4e388205fc24b177a02fc444424d849a07ac0a48878849b21f410789c48497275c0e788888493092443e81cf139909260e181eb10f509160278b5c847f011c4bc423d969207a4322423780060aa2119c3710465065e0cb8054821b043402840a9815202aa11ac52918d908ce1e68df084630934125877c845f0c7c305422b93922744113c1b913c508964e381cd1385086e16284a680030b140004215858a10e2030c0610e89083e1718744841b0b943a2420785c21d12100c3630e8907e61e4874483eb0b7c3a241ef85ba1d1202fc05f0e8907ae174874483cb0f043a241d585b21d120e7c2d70e89073616a874483930b4c3a241c585a21d120e1c2cf0e8906fe166874483770b2c3a241b985921d120dbc2c70e8906d6176874483630bac3a241af85ce1d120cdc49b0e89064624f8744811b0be404640af891202ba01dc7eb007500ae231802a812f025c028417984e201420b3c54900a1058603e81b082930b6c3a2414792aa0e2c1c48956828b25444aa838d13a9050e0bc825104e608e209fc3ff0332379c1a54135836e0fba099c51f0ec104c665a821c80b3125402c8dbc825b05845d5411b986e0afa087c4950912025202ac055063a1d12085c3670e8904064428159134103e6200805081d307bc3a240e188d22c3206ec2af0e8900be01782aa81a7008c3ab40c180f20b0a031c0630e8900de18d80370e89015e02b8b8c81530fbc03e8106812b0c5c054874480ff29d4608404787ca375a01fc415183100f6028810d01b201442a4814f01a601442a480c10436130401e84350ab900f60698051007e2e3c27984ff1a86152410d84c10bd63a3401e82a31b321eec1b88263197900f601e80d300a200fc5c784ff09e6152410d84c10bd63a3406c8073018210042fd86af1a86055c658853f00a22fbc04e8be9026a188446888db11ae2334469882f08a21494023403d81a6014401f8b8f09fe13cc2a4821b098217ac74680d900e62fbc6a1809d02ae03040b286951c5a32c45f080e9007900fe06980510a92086c260815701b22fbc06085e700e600fc0b285571c5a32c42828be11576027404a85cf007b188446888d511ae214401e88d2807f034c02885490af6086c26080c1007e30f42ab403f81a6014406085dd0802179c2a480d900e615ec2c0821b0982055c5f785cb0886125c20c8c73086e02741b882a301ba051401f806d000a0c941f783a9029e052446888d51196235c46e88cd05c21a8a01fc53f00a2100420c84431d0615a45f7849700e6055c07080ff02020ea41f7832500fe08e42fa814f007e03a607c80e8807f027431088d111b6235c46688c9007e236207cc0f905da0b8c49640e180e603840a780e9028e03e643082e110b103a649d885f05ca24aa070c09d00e6173c31080e911a9037615e80090016394a06cc10b00a100fe22b803e81a7014420080d3083203642a985e9086d0366069850500a2042c10580730a0e03041088c0d01ba15746588be100e203642e787a503de2ee443740d9813a247c467891701b2215a06ec21100a2034c282850702160274105807309fe13cc2d180c10aba32c45f0813101ba10d42f540dd81a613fc27985a3018215ec2fa8c3d037e05fc07c40d985ca1882069cc0b041e043c06085570bca2e3a061c16719410306028814308022e4c060854d0bc62e3a060c3d30286046c5f785490bce350c614807316da03042e786210335030606083d30bce350c5c78ca702860642060c5e707a6350c5c78ca70a9230a40398143023608440dd81d501ba02a458280d90eae034c06085e102660e440a7893081831c5406180c101c224d4163892c81c30b440da40d981b206e206ec3d30bce2e3c0a1811b037613fc625852d09e6084420085fb046208b46a18549185201cc5f785cf102a072406e81af025a35e40e140dd974604fc4828ca501c2) (q (ReplayFast.packedGroup 6 0x323c5078ae51da504be0868736811300f40f4874d021a093407e8089025e1bf20f8cb5500e507a6172826a839306640e4415d82ba28aa0e7c35904ed0576113815c8113022437b4077808a0a4413780768393060437e415d86fa285208ac1151596086a070c1f106d502961ad8045859e179c2f085e905d20bb42e580450a7e03840e7867d014a0b440f48299041e072415081b1041a26a40ae829c85430ad4457420f841e073a14cc451089e0a640d88a0a853b11dc252868f169107a62f480e11436011417682e9059e17a40e780a5054e17a41678a46814b013c05241cf8bd2038417481e881c30b3c17485e9008a03840e781ba820b0b9408340e181c2157a022c2cf0bd20ba41768045053a0abc600810505420ba41768045053a0abc60081050bd20ae40fa82a485730ae4176829d020a17a445e42b985d20bb4022829d055e300408285e9056b07bc15242af85d20bb400182bc853b0a7416782e90bd206ea14ec045059e17a4174829c854f07d40f788bc854b22640d88a1a808b0b3c2f480450eb50a7674380e2852f06ec58680e2846f1b7c2cd86ce841f0ba46f441e9859e038a0e7c2ed05d20aea0dbc2db07dd068e17b82eb05bd038e07181a3036e07bc51940e3941e038c52341c986da0a7410681b112b906ee0e782c70376072445e41cf948e289c0ea88ae8377071416341a3941e280c0e28a1a81c706ec51340d1872a0d8a052c2c10ab9004e00980190569017e00c801300be228445481c5116d017e02f81b1039228b202fca4103aa288a00cc2cf0026230451a81cf14b1004e00988c100be083c00c405f855e292200cc2cf14b1004e0688019014a2aec50e805f002611c44ba4013957626fc0d18de90b2225b45328b490c7e2b1c15d82f7072e038c19b8471128223e44ca8bcd0026112c21e8115057e072c75241a3957626fc16b8a5103d62904198811b14ca068c5ec8757071a25b20d1c47f05ee0fbc1d4896d03d22d24321865301c616744a0865f14c1017e02f8a1c81a32ebc50e40a58032224c45b805f88c608dc561401980be224c00c88b3035e22a406888bf0cbe218c71a82d70662046c53280a505ee0fbc1d480e510d9034600c88b3035e22a40688a650323046c24882bf00060a9208dc2d706620ae2068c019116606bc4548499175e0b5c1988abb10ea02941c382f708e20fbc4ba83a900c221b2052c75717b20e344364019975e0aec238887108a60e8c43683a114ca0e5c17682f7070e126419b88551576006443a8975169218fc56381150396018445f8b43023501862e680d080bf017c0d882cf1491017e14b81b500be01840d88a3d014a0bdc55d89bb03221844152893d000a000c071861d05ba2b344b4419185ee0e1c0da81b1147a018c16b833105c60fbc1d5875b075229940c88969047a038c2b1893d0cbe295a052c67d137611ec5ec82a71c662db44b4833b11fe295447a81a300ea029215dc2bd057610f411b42978362126414b82cf14110b1e51981b1114509261ca821c82fb09e40be413b84920b1c51f40d18ac608f2052c0a501a204ea052c60f0c460292090c12113e10de61158bbd02a104864f6854113e904761678250823301744b381b10231026604c811d150204821b6c86910ce07bc435429991720a6444a424f849e27244f1820f11010d561108cdd04390d1e56c82a31bc60a9421e8b73006d05260a4836c85370b5c1a383eb05bd0806100829b038708040e1888f036e22720e1c201039207d44fe41b987ce0b7a0a4c149035e0de20a4c1b9038605244ff41b98372281a103c355044e081c51942278376089a1aaca0306aa0df60e68a1a837306e4510437986da073410389fa86ef267c0ac888286e30b5c544435f8e9a0d7c3ad436f88ce2aaa1b6c36d140a27f40e28a1086db0db450f81bb14750db60db81ef145101de6c68b5a80a301dc028436b954e01420dfc1bf00a1096e12d8050847f08fc0284247848e0142135c26b00a108ce119805084ef09dc028405980b2014209fc13f00a10da65ff805086cf2aa40284365971601421b1cbf900a10d867278050808f011c028403f807e01421adce5900a1087e10f805083db07b402843559d3601421a6cdf700a10d2e7508050868339ec028433d99160142196ce2f00a10c7e6fc8050863b2a64028431b9bce014218bcc7300a10c3e2c58050861b2fbc028430b98060142182cb1d00a10c0e594805085f32ab402842f7882a0142176c3cf00a10bae1e6805085d30f4c02842e7882e0142172c41900a10b8e1b7805085c30dac02842df886e014216ec43300a10b6e218805085b3100c02842d787fe0142127c24f138e083443f425184a20142127c1b5049d0b561208a6a804f16841dc802717e206f40c642d382e60764592403180a20ffc241803085a30b4416988ad03de22ea169c20d03ea2912168ca19112e06c4506412181320b445f9812085a3213c2cd881a81130224368428185020142167c43500a1042e085874c859b014401b835904ed0b2e2a289f481eb133c07a84c684db12dc13642c988d20152163c87f0392273a15ac8c11492072451a407d84c637fa03bc07d00ee2ab2085c10b0eb5094612882b51d36083452942b5836a083c50d425184a222d214dc1eb0386052444542578536095a140c435012904d615a84cf01ea) (ReplayFast.packedGroup 6 0x9c00f8005009211c412b404389c2055c0218465008a00145da8049800a0c1c0244043808a055c07584cf015e043405640138eb60114013801f02ae14fc07a804313a6004c4f582e108ca2c244ee835113dd010e0ab846b008a009c00f806b024e2e9c23780e900862e52035c157008a009c086846b177e0884111806b10e503d6013839881d3025417080e881bb14fc1ac80f5012a03744c0805901f60d4443d40fb82b200c206ec04502ae2e5c5848883133e119467c40ad85c20d2400f8027012a055c11182211a2611943348bbf031601ae0fb8cfa80b304044c0402782ae01640138b77003e048a025c04507b1012601e84af096a02b2013c0270052055c00f805900e236cc0358d1b06120a7c0d9804b18963244037875700920512037c2d7034501260be8cd4804f04340ab8059004e0d24024825a806326641a889a0804f055c02c8b6b003e00c4189806f008a088413c802680df2dac00f815700b200c41898045009a2d741b383eb00de088413c81fb020d01be0ab8059009a2d745b5801f00620c4c0228685034e01bc5bf81d703ba27dc4e589ed13c223ac4fc80dd08ee1734251406f82ae0114111403180b21fc4018405985c201c2018c06f006201640d98137091209e4084405980920d9c1f5805900e101be038845f07c6016618883608063312c648803080ab0b9c1a58cf6803f03ec00f82f10165007e07d805502ae01bc088801f00b20b8416b81a30d29044624382f305f20c0c19084b9172901be02a80fb05c201bc17982fd053501be08880fa80b321bc17c83eb05fe0d8202ac157048a03ec037801f00aa0162088c2e100ba157424680f30965016600f80fb06c2016468940ad85ae112414784c880df03ec17e801f00de01641b0406f8caa344a02ac2eb0d2a21ba016c2d7089202b46ed401f82ae007c07d817b00de04b41dc401f82ae03ec0bd82e1003e0adc0168ba500a900b60ab843d056e00b45df848d05c20114088846f024a0b842ae8043812e010a088c15703260be419183ed021a088c110811f10e607dc256800e805b2efc170830306ca0d0c0168111064604ac0948045001e07440c580b903ee09d4110401f82ae03ec170816f02f611242358303003e0bfc17586950771007e00f811082df0b5c0b7417b85c20b5c24382f308ca11240b7c3210856064c1b3415d800a157207dc15700e203ec55d83b881f7055c6e5848705ee03ec232815c81f7133407d84ca82bb195455d8d12823b11a4718406f809e01ba08bc2951c1d04465ae805481f7011418b40f5862a0802076c2eb047d03764f082cb13d9033e24380f48187001418b8089068e1afc0a440bd80ba14f2059c2e506c102ae002837481530374162408d81661b5a002c0d904c6001404682cf039e098c0468005059e06fc171826315b1023600282cf05c6098c038850d011a02a40558553033902ae13182e31bc6081a054c26305c61434131807105c602ac0cc8553015102ae564816f02b9023613182e3000a0b3c0558bd7159202340ae40ab800a0b3c1718263015615440468de302b902ae167800504c60b8c286808d0156154c0e440ab84c6155c054c6f902b9023613182e300e2378c04684c1040d02360fc875c800b0b74167808d04c61afc17282e3069e00145c38443064a0fbc1d480250281023613182e3175e0b7416782e505c6098c054808d158a2ef45968dcb090e00240018d1701560eac19284470bbe1702055c3b31b5a0de2054c26302390246186801b0122087204fc2d907dd02261a3805480fb372c1154065989a31542df405d97a2019401e805d021a35d2032c07d013e1534295852705062f4402e810d05ce31a413181071a7601942248e3f0ad6030c74f818f05b632740544065813e0a0c5e880d918d20b9c27f850304c201ec11c81f30221017603e82e718d2098c03282eb013e2f4414181d30a9a01741238469012a08240ff8b77020d017604482e700fa00f405e8bd1013e1534295806505d6074c14183bb021a31a41318cad0b8a03ec0e0856b05ae0fbc11483711972025411d805d193a02ac19f80cf01da189c39b865b19861caa044c2e700fa00f45e8809f0a56149c03282eb0506142412a8c07045e15ac0bd808881f70b9c1238c55189a171c2e28c92818708a4155406585ce098c16f807d0186027c032852b0a9a0102061c33d04c60c7c17382df05b2043463487370e9a1bf4386875f01f61b5a05dc9450ba224fa03ec07d05ce12d412384c3007a0434110408985ce0c940db407d84c6157a01ec263008a12fc01e8e1103da0d3403e8041997a2b3c650403d8112098c022804704f6311401e832d042207fc020403d81760224108803c817712fc022826301120b9418b8047188a10f406140b38e6e1d7c3b08e390e31010625f804504c60b9408380b3008100f61318045008e12fc01e82e5188a0b7c05d8cbd088a16b4196820b0b1d02ee182819681130224270807c811302241b4826303460b64086874d007a02ec39b875f1cc21d8205dc6d10dbe0fe436e4089811200f406c810d0eae1cdc051c7610ebe104412180a3046e029a044c0d9007a1d7c0448761008a098c17282df07e20c5c097824301761b3c2f88573065a164c08b40bb8e5638e4134874d0106098c2f880f11cc20ac42b9871901761384195832d04aa)))) (q (q (ReplayFast.packedGroup 6 0xcc00b83a50095009e00285c70a9a0b22012c045004a00a40158037004e0522015c045004a00a40158031844a2b0400b402b86b200a4012804504ed00a60148bd9002d00a602282f71c2200a410c8217005600c4023809f014a0232018c2f7005601140dc402b81b200a410b8025005637946dc8017009e2d9c0ed800506ea0b5c1938abb05ee0ea41f78333024226040a68923123e243c4678195124100ae0128045000a00c41ba402980e200940228029005600c617b82d705be005c12883a9178500ae1ba8088804b00943ab81e5093201140544025821a0092014c045000a00ca012cb63008a00cc055804516c600cc002875b004a14441ac8e110932004c37781470dc90096260816d16c60114012802900620dd4015833b06620ce409f882900062b0c13886fc8063011401940258052130410b821916c6179406c8025005601cc0a7810b01562172012ce11008a023407c80250bed00a602285df16c605b410884c10eae372c1728bd103ca00c41ba802905ae0cec198833907de06640c0837b0e0a00d437a4031808a0b7c0e182d7068d00ae0228b6305ee0b5c16f8029802e2ef40df400f80d2019c007402581f20bdc5f082de804309e4751401f83c2025a00cc21d0b1a0342008c4530229000600b82fb009e0bd41808959005a00fc0008b61032e2e945ae802500222dfc00f80e5147e28544c988f7003226f200fc939125e243446f891500330d7c194847b02b614fc149400193d2256400b82fb060200b40d182d913da00042e580f9007e0acc07285d1003224e405d835f06de087a00cc073018e2fb400c835f1499006602e816b01ee082410f8c1d09663aac26885188003005c17d81a305b200b4159830112b20004523802506be031c02e803d11f6313c0b580f7003100060ab801705f6068c16c80f9007e00b4159838705ea0c040008a3f142a0d7c29f82150d222a94563868b11ee02740c28c6302d6264a000c01702ae25640728001127224bc5bf816b06be087c48a890d007a0dbc23d802104ba2512000c15700e6031c0008a0f11da0d7c0b580f7042e313c02e80199d5612ca000c451000233b410a847b0a7e0d7c5bf89b680031a4c33c8000802f00ac0148019002e007c1678140804b32dc4a1401f804a0d3c00f402b96c6005a014c01700e205c44f0801913da07bc4e54019802e0064013c071065e05c44eb89ed038a278200cc0171bc6005c014806d009a00e4038815716f20cbc16786f9064e0cec00c831b0552112c0138a59120223dc4c98075030e022a013c005033227b40e68287039a066c47889b3131628d459181950c6628dc29d8b8916bd0066015801780320b3c00c8959002e12640dd8027006222bc0f78899093206ec02283d908e20e1c1d088c715760afc437887716860184462403192b208340d88a0f0b22293c0188615149900c60d8820d141e11c44c6815f008a0f641c38abb00c226da013c017093206ec00c8959087a009c10681b1141e2f3408c4027893206ec2488495091a111445788c310ee231c0f785451132009c462844f0b9a0a740188ac910dd009e21e8445008a30dc2c483d9054603e41b583350739005e4448019004e291c00b8b4512cd005e00c82570b22293c55d89b71586283c00b895900c6259c5a48ea50c7e2f040e58ac702c62632013c027008607d44e5404380322d1467d402783ea0a9401386110231009e0fa82a5003201144ac83d903760bdc1d08397066e11c4531822911f6265c55d802700bd006600c803382760a2401980430092291c0f588bc809306d40d788ae808704ec1448033051a22d2019cdcb05ee0b7c16b8ad8804f270422c818702710066013824f000a25640a8865f0066010c0f281f901ce1d5c45e824b118a0bdc0c882ef089e231c2f583b30032067c23b85631086211c04d84e3039615e2021c24f000a22d452e8a5303aa018c515875b05de00642a08a5b1cd60dd45b689bd02360e1c0308a5e804f010c15680270455010e4ac80550092010c0018ac480ab28ac6e58387000a033c2e588b512b2018c2ef85e514be29742b18abb047a26f2021c005105208ac067807d05ee05442ef80430765012607388a2808703646d6402782d2054200fc2cf0449004e00980b30026007c01380630276010c0ab80270092133c02a84630636132c24480be80ab004c013801f045501260098027003e0b32021c013004e007c02180050275010e00980b2805b0b840374013804e007c0098281059e0434018829f004e004c00f8743008a055c1108223037a09ec0218153174e2efc0c5818d03b200b404786a102960ee2021c2e5016a0dc406d40318026009c00f81ba802704340ab8031009201140218b4f090a12245a2804b00ee004c110808101dd010e01881570092007c013800504ad00c60ab8045099e0b84075810d0442004c013803100862e643ad805503fa043c5ca818880ab0b84013801f1b86016427080dc8087055c02284cf01d60434110827d00aa117c02180ac80b326041bb854300b1010e0fe830e8063055c022810d0442164c1878157008a133c175875705c2004c013801f0062370c56b895307222732018c0430eb6055c0228b99099e0b840758013004e007c4c081590062043c5ca89f50a8627c2021c0271111004e022806b015e010c009406b82ae) (ReplayFast.packedGroup 6 0x3fc015815d00ae010a003c007007a043410e40078006005c015815d00020054002813d01fe037c06a8bdb00ae05fc06d800f00da1cea001c0d9021a000c3ab801700ba00f401a4003800a005c0d182eb005601740318047056601d2000c2e5002e00ac02e801502ae00f4002853f0002010416d815d00be000c004800d000e002c01780d91a9e0c945c6809502d6059400d8075073e260423a843d0916007c18683ef030602c405b8117003a1d5c00c81cb0021007e17280170056017400d80750012356c006805f00060c9406c8d4f00c6057402082db007a05dc6c683ef0162043401e805506a9006e00b802b000a000c0048007005e002c000815d171a025400a816501b2018c02e803d00d6006c3ab810d00a206a404880650042034c39b80390145006e0708c3d00e60e0c35a400985ca006c0048003002e00ac0ae804105b6000402e8055018a01dc1f7401b8012005c03184e10002017401e801b061a1d5c086803b01b2026400b805d007a00042e189f880370024001801700c600ac0ae805d02ee000c00b802b02ba002403184ff0052017401e80010b8600540ab853f003608b41b1810d0eae036404e821d1cae072c070801f08ea12344c0801d002300440f1401b820a000c00b802b02ba002402f804105b6000401e8c9b018a012c11c825904a60872004c2e50006005c031802b00be057402082db00ba00f40358009035a135c418801b01c213fc61e80491946094c124401b802e000402082db00c6000c00484d700960174015815d00be20c40d6803d002a008c102801b00c9008e1728001002e010416d80630006002426b804b00ba00ac0ae805f106200540118d9d00a605ca011c01700560574035803d002a01c411a814304390026172801700d6000c031802b00be057402082db000200f400a802305fe00fc34a800904ce05cc192846b19460fbc62583450ace0d8c62a8b0f0261008e00b80030002017401e8015000a013c186801b0eae170c02c802280a30b945d64023802e017401e80010b8628e43ab801700ba00f4011404f802e01ac001806300820b6c01e8015009e0d1402d80e1187a014410e405b85ca000c00b802b00be018c00a80050a3211a404a805380d239e2028c2e504e60c7412985670ad2044a027c0170002017401e80550b85000e17280170056017c0ae804105b6000400a800500c201bc3ab8003055a01b4027805300d6014402c805b06ae328a028c0170056017400a81ad00f620c4028830905a5014e1728017009e000402e802b02ba0e7c1c2806300a6000c1568757000a01641148051802e00ac00a8005012a0144007404f8006005c000875700560574002804f091614b46ad805992b20e4452783531205013e172800100060ab400b801500de00ac02f804105b6017401e844900ea0e0c0e383ef0172016402785c28007005c015815d0002275c246800300160b0a001c2e5002e275c02082db00f200fc0018e7880f3005c015815d091a017c05e4077873e0e1202cc01701e6018c282802b007a005400283ed06460cd404a800f1aa6071c28d80b90426082472b4053802e017401e805280ab09ec0824053873e2faa027c20901b201ca025c2e50add01061728041000a0b7c00080170056018c0ae8047023a12346504047802e00ac002831306e62b3a020c2e5088a001416f8017000200ac020806280030b94002801705d6011c1d980010ada16d407682b3046600b4015805d007a018c03a8c55028633ac10e40018096005c00280ed056600b4175823300560054224806302ba01c400080268097005c015805e802f043417280d9007a001436b875d0e6e09040fc804b184a2f4402a80170632164c56d80ff0d5a040c24c80588097012c3af803d0eba036436b8d310e321cdc00a804f04121caa025c2e501b200141ad801700ee1b5c39b804b074a037c5e8872b00a61d8203bc03d0eb90166025807700f211a402c4079800a005c1d180e280ef012c00b83a3059e0a5a03ac005096501c6002826c80df0014101406d85c21d2a035c00500f1019e042801480c7087c00a40618b56005202fc00518390166002855e80ab0b9402e8aaf002a091c25b804b0185014e1208be2809f090c5f18760807b00f4012404d98fa304201bc361002d00ae2618014805300543dd802f15ca000c0aa4015821a0054015802d006d005602780290056005401e8223044209e402680050abe2cec06c8c69013a23ac4fb89ed189e173401c404f805200ac01e8223000a01e4070404d800a31ec03c8c1d18d900e612680fd0462104c0538736802b005401c8e4b05ee014c01582fd096a12bc01e8029000a0b7c13f80ff0126088455885b5173a3a9a01cc02b002a0bf4014803d0602001413f81050196345c1104015805600a401c854d008606a40d5827f007a0364110822303e207640f381cb002a03fc0a0401580520684597888913e226944c08459002900e60028038809314141b1816115fd010e0028122807f00140d180c0805f0014017403993c227d41a889d68053043439b800501b200a401c82e506b600fc36f86cb0c321b7201fc02903be0904145865714de1d845f3870c807300ac17580378eae00f401480d9006b1d74019c7370dae2fcc3b0402b80e200140198017008a012c06f82208053001402e8bd100e2)) (q (ReplayFast.packedGroup 3 0xc3ad874d00fe1d7a001c0050006001c00580870011002e003802505ca00040038005026a001c0018031059900261728036800f0b941b08003800600140bc80c901990016000812f0eb603643b086d702660b52001c75f01b2000c022859e8007036436b82e50002011400186fd025e090c142875b000a1ba454580130ec211042228447050631b41ae8220800b0ff4104872b04ca38042f88a8116a619642b984e1010618a45bd8c7e800704bc000875b0ebe29f406c86d68003005c0158015000a0004001806302ba01ac00380e101b209fc07f806700120bac01681a301ae009c04e83e7100a003a004c0170002) (q (ReplayFast.packedGroup 2 0x1d84002872b00061d6c142874d01b200cc36b875707f6388c0788657029e345c3248e5514f602840ba81a50e19002e004800500061d34395830b06821bf412f8e810dad002600080030eb61d34003c04d0ebd0016000800504ca000c3ad874d01b21b5c1fd8d471c4e1c6432b817914de34b43b040058002) (ReplayFast.packedGroup 1 0x10d0e6e0004001800902ce1d6c38c800b1ae21d82001c75d0002000c3a6875b000e000400580030eb61d343b0800508761bf2002c0010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18674 : (runProg 6 (evenMask 217) (s18674,get4 s18674 0) p18674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h42 h64 h72 h76 h79 h80 h88 h103 h106 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4021 u8 8) u42 42) u72 72) u106 106)
  have u81 := (R (R (R (R Z4022 u8 8) u42 42) u72 72) u106 106)
  have u33 := (R (R (R (R Z4023 u8 8) u42 42) u72 72) u106 106)
  have u97 := (R (R (R (R Z4024 u8 8) u42 42) u72 72) u106 106)
  have u39 := (R (R (R (R (R Z4876 u8 8) u42 42) u72 72) u103 103) u106 106)
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u92 := (R (R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88) u128 128)
  have good : Claims4 f s18674 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5601 u42 42) u106 106),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1402,Z7739,Z1402,Z1402⟩,(R u109 Z2358 109),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z244 u77 77),(R (R Z6823 u24 24) u88 88),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u93 Z1594 93),(R u49 Z2591 49),Z3759⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z7157 u64 64) u128 128),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,Z1854,Z2772,(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u93 Z1083 93),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2122 109),Z2983,Z5106⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5718 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R Z1464 u76 76) 92),Z7770,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,Z2435,Z3375⟩,⟨⟨Z300,Z6851,Z300,Z300⟩,Z1751,Z2646,Z3847⟩,⟨⟨Z927,(R (R Z7233 u24 24) u88 88),Z927,Z927⟩,(R u109 Z1905 109),Z2796,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z1148,(R (R Z7574 u24 24) u88 88),Z1148,Z1148⟩,Z2223,Z3028,Z5191⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5840 u42 42) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1503 29),Z7803,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2508 113),Z3501⟩,⟨⟨(R u12 Z471 12),(R (R Z6877 u64 64) u128 128),(R u12 Z471 12),(R u12 Z471 12)⟩,(R Z1815 u97 97),Z2672,Z3882⟩,⟨⟨Z969,Z7278,Z969,Z969⟩,Z1968,Z2841,(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R u93 Z1287 93),(R (R Z7622 u64 64) u128 128),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u12 Z2251 12),Z3047,Z5422⟩⟩,⟨⟨⟨(R u12 Z156 12),Z6758,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1552,Z7834,Z1552,Z1552⟩,(R u113 Z2550 113),Z3620⟩,⟨⟨(R Z562 u76 76),(R (R Z6958 u64 64) u128 128),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1832,Z2734,(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R u92 Z1017 92),Z7362,(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u39 Z2035 39),Z2893,(R (R (R (R Z4888 u8 8) u42 42) u72 72) u106 106)⟩,⟨⟨(R u92 Z1348 92),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R u92 Z3088 92),Z5507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5624,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1441 92),Z7743,(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u109 Z2365 109),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z267,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z267,Z267⟩,(R (R (R Z1628 u24 24) u28 28) u64 64),(R u113 Z2605 113),Z3764⟩,⟨⟨(R u80 (R u79 Z806 79) 80),(R (R Z7203 u24 24) u88 88),(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,Z1859,Z2776,(R (R Z4814 u8 8) u72 72)⟩,⟨⟨(R Z1119 u24 24),Z7533,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2197,(R Z2993 u106 106),Z5137⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5740,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1473 29),Z7776,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2459 u16 16) u64 64),Z3452⟩,⟨⟨(R u79 Z343 79),Z6858,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1762 u97 97) u106 106),Z2652,Z3860⟩,⟨⟨(R Z932 u81 81),Z7249,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1937,Z2817,(R (R Z4840 u8 8) u72 72)⟩,⟨⟨Z1190,Z7589,Z1190,Z1190⟩,Z2230,Z3032,Z5354⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5851 u42 42) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1508 29),(R (R Z7811 u64 64) u128 128),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3536⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z6884,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,Z1820,Z2676,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z980,Z7311,Z980,Z980⟩,Z1973,(R (R Z2864 u24 24) u64 64),(R (R Z4865 u8 8) u72 72)⟩,⟨⟨(R Z1304 u81 81),(R (R Z7646 u24 24) u88 88),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u12 Z2262 12),Z3051,Z5442⟩⟩,⟨⟨⟨Z183,Z6771,Z183,Z183⟩,(R u29 Z1557 29),(R u113 Z2554 113),Z3641⟩,⟨⟨(R u12 Z580 12),(R (R Z6975 u24 24) u88 88),(R u12 Z580 12),(R u12 Z580 12)⟩,Z1836,Z2749,(R (R (R (R Z4792 u8 8) u42 42) u72 72) u106 106)⟩,⟨⟨Z1025,Z7378,Z1025,Z1025⟩,Z2044,(R u113 Z2928 113),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨Z1380,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),Z1380,Z1380⟩,(R u109 Z2318 109),(R u92 Z3098 92),Z5530⟩⟩⟩,⟨⟨⟨⟨Z35,Z5660,Z35,Z35⟩,⟨(R u92 Z1448 92),Z7748,(R u92 Z1448 92),(R u92 Z1448 92)⟩,(R u45 Z2394 45),Z3320⟩,⟨⟨Z283,Z6842,Z283,Z283⟩,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R u113 Z2615 113),Z3794⟩,⟨⟨Z894,Z7218,Z894,Z894⟩,Z1864,Z2780,(R (R Z4824 u8 8) u72 72)⟩,⟨⟨Z1139,Z7549,Z1139,Z1139⟩,Z2209,(R Z2998 u106 106),(R (R Z5150 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5785,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1486 93),Z7785,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u80 Z2474 80),Z3458⟩,⟨⟨(R u65 Z441 65),Z6863,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1789 u33 33),Z2662,Z3868⟩,⟨⟨Z954,Z7257,Z954,Z954⟩,Z1951,Z2828,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R Z1196 u88 88),Z7598,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2237,Z3037,(R (R Z5397 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6714,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1528 93),Z7818,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2525 49),Z3575⟩,⟨⟨(R u12 Z515 12),Z6907,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1824,Z2680,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R Z985 u81 81),(R (R Z7334 u24 24) u88 88),(R Z985 u81 81),(R Z985 u81 81)⟩,(R u39 Z1983 39),Z2872,(R (R Z4873 u8 8) u72 72)⟩,⟨⟨(R u92 Z1335 92),(R (R Z7654 u24 24) u88 88),(R u92 Z1335 92),(R u92 Z1335 92)⟩,Z2276,Z3066,(R (R Z5457 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z6801,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,(R u93 Z1580 93),(R u113 Z2558 113),Z3675⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z7008 u64 64) u128 128),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,Z1846,Z2757,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R u92 Z1035 92),(R (R Z7489 u24 24) u88 88),(R u92 Z1035 92),(R u92 Z1035 92)⟩,Z2073,(R Z2942 u125 125),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R u92 Z1388 92),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R u92 Z1388 92),(R u92 Z1388 92)⟩,Z2329,(R (R Z3181 u61 61) u64 64),Z5550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5690 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1457 92),Z7757,(R u92 Z1457 92),(R u92 Z1457 92)⟩,(R u109 (R u79 Z2412 79) 109),Z3337⟩,⟨⟨Z293,(R (R Z6847 u64 64) u128 128),Z293,Z293⟩,(R Z1735 u33 33),Z2628,Z3823⟩,⟨⟨Z921,(R (R Z7229 u24 24) u88 88),Z921,Z921⟩,Z1868,Z2785,(R (R (R (R Z4831 u8 8) u42 42) u72 72) u106 106)⟩,⟨⟨(R Z1144 u88 88),(R (R Z7569 u24 24) u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2218,Z3009,(R (R Z5175 u42 42) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5798 u42 42) u106 106),Z88,Z88⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7796 u64 64) u128 128),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u49 Z2490 49),Z3495⟩,⟨⟨(R Z455 u77 77),Z6871,(R Z455 u77 77),(R Z455 u77 77)⟩,Z1811,Z2668,Z3878⟩,⟨⟨(R Z960 u17 17),(R (R Z7271 u64 64) u128 128),(R Z960 u17 17),(R Z960 u17 17)⟩,Z1962,(R Z2837 u103 103),(R (R Z4854 u8 8) u72 72)⟩,⟨⟨Z1200,Z7612,Z1200,Z1200⟩,Z2241,Z3043,(R (R Z5401 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6754,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1533 93),(R (R Z7826 u64 64) u128 128),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2529 49),Z3615⟩,⟨⟨Z554,Z6912,Z554,Z554⟩,Z1828,(R u113 Z2719 113),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨Z992,(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),Z992,Z992⟩,Z2030,(R Z2889 u88 88),(R (R (R (R Z4884 u8 8) u42 42) u72 72) u106 106)⟩,⟨⟨(R u92 Z1344 92),(R (R Z7660 u24 24) u88 88),(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R (R Z2292 u76 76) u106 106),(R (R Z3078 u28 28) u64 64),(R (R Z5491 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6819 u24 24) u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1590 93),(R u49 Z2578 49),Z3729⟩,⟨⟨(R u80 Z710 80),Z7022,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1850,Z2768,(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R u93 Z1070 93),(R (R Z7503 u24 24) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R Z2081 u72 72) u103 103),(R Z2970 u42 42),Z5088⟩,⟨⟨(R u92 Z1393 92),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u45 Z2337 45),(R (R Z3206 u125 125) u128 128),Z5586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5606,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1406,(R (R Z7740 u64 64) u128 128),Z1406,Z1406⟩,(R u109 Z2359 109),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z247,(R (R Z6824 u24 24) u88 88),Z247,Z247⟩,(R u93 (R u79 Z1595 79) 93),(R u113 Z2602 113),Z3760⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z7172 u64 64) u128 128),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,Z1855,Z2773,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨(R Z1091 u81 81),Z7522,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u109 Z2128 109),Z2985,Z5114⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5724,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R Z1465 u76 76) 92),Z7771,(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,(R Z2456 u64 64),Z3384⟩,⟨⟨(R u39 Z319 39),(R (R Z6855 u64 64) u128 128),(R u39 Z319 39),(R u39 Z319 39)⟩,(R (R Z1759 u97 97) u106 106),Z2649,Z3854⟩,⟨⟨Z929,(R (R Z7234 u24 24) u88 88),Z929,Z929⟩,(R u109 Z1906 109),(R u39 Z2797 39),(R (R Z4837 u8 8) u72 72)⟩,⟨⟨Z1167,(R (R Z7575 u24 24) u88 88),Z1167,Z1167⟩,Z2224,Z3029,(R (R Z5320 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5847 u42 42) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1504 29),Z7805,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2511 113),Z3503⟩,⟨⟨Z491,(R (R Z6880 u64 64) u128 128),Z491,Z491⟩,(R (R Z1817 u97 97) u103 103),Z2673,Z3883⟩,⟨⟨Z970,(R (R Z7282 u64 64) u128 128),Z970,Z970⟩,Z1969,Z2843,(R (R Z4859 u8 8) u72 72)⟩,⟨⟨(R u93 Z1292 93),(R (R Z7643 u24 24) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u12 Z2252 12),Z3048,Z5428⟩⟩,⟨⟨⟨(R u12 Z161 12),Z6759,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1553,(R (R Z7842 u64 64) u128 128),Z1553,Z1553⟩,(R u113 Z2551 113),Z3632⟩,⟨⟨(R u12 Z567 12),Z6962,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1833,Z2736,(R (R Z4787 u8 8) u72 72)⟩,⟨⟨Z1019,Z7364,Z1019,Z1019⟩,(R u39 Z2036 39),(R u49 Z2895 49),(R (R Z4894 u8 8) u72 72)⟩,⟨⟨(R u92 Z1349 92),(R (R Z7667 u24 24) u88 88),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u109 Z2313 109),Z3092,Z5519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5634 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1443 92),Z7745,(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R u45 Z2383 45),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z270 u8 8),Z6839,(R Z270 u8 8),(R Z270 u8 8)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u113 Z2612 113),Z3771⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z7208,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,Z1860,Z2777,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z1127,(R (R Z7538 u64 64) u128 128),Z1127,Z1127⟩,Z2198,(R Z2995 u106 106),Z5138⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5751,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7781 u64 64) u128 128),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R (R Z2460 u16 16) u64 64),Z3454⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6860,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R (R Z1763 u97 97) u106 106),Z2653,Z3861⟩,⟨⟨(R Z933 u81 81),Z7250,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1940,Z2818,(R (R (R (R Z4842 u8 8) u42 42) u72 72) u106 106)⟩,⟨⟨Z1193,Z7591,Z1193,Z1193⟩,Z2232,Z3033,(R (R Z5356 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5852 u42 42) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1509 29),(R (R Z7814 u64 64) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2522,Z3566⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6901,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1821,Z2677,(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z982,Z7322,Z982,Z982⟩,Z1974,(R (R Z2865 u24 24) u64 64),(R (R Z4867 u8 8) u72 72)⟩,⟨⟨Z1307,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),Z1307,Z1307⟩,(R Z2263 u42 42),Z3052,(R (R Z5447 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z6773,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,(R u29 Z1564 29),(R u113 Z2555 113),Z3642⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,Z1837,Z2750,(R (R Z4795 u8 8) u72 72)⟩,⟨⟨(R u92 Z1029 92),(R (R Z7382 u64 64) u128 128),(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z2067,(R u113 Z2933 113),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨(R Z1383 u28 28),(R (R Z7673 u24 24) u88 88),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2319 109),(R Z3099 u128 128),Z5531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5662,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1450 92),Z7749,(R u92 Z1450 92),(R u92 Z1450 92)⟩,(R u45 (R u39 Z2396 39) 45),Z3325⟩,⟨⟨Z290,Z6843,Z290,Z290⟩,(R u92 (R u80 Z1638 80) 92),(R u113 Z2616 113),Z3797⟩,⟨⟨(R Z906 u17 17),Z7221,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1865,Z2781,(R (R Z4825 u8 8) u72 72)⟩,⟨⟨Z1140,(R (R Z7551 u64 64) u128 128),Z1140,Z1140⟩,Z2212,Z2999,(R (R Z5158 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5787,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1489 93),(R (R Z7786 u64 64) u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u80 Z2476 80),Z3488⟩,⟨⟨(R u65 Z446 65),Z6864,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1799,Z2664,Z3874⟩,⟨⟨(R Z957 u17 17),Z7258,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1953,Z2831,(R (R Z4848 u8 8) u72 72)⟩,⟨⟨(R Z1197 u88 88),(R (R Z7604 u64 64) u128 128),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2238,Z3038,(R (R Z5398 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6715,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1530 93),(R (R Z7822 u64 64) u128 128),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2526 49),Z3595⟩,⟨⟨(R u12 Z522 12),Z6908,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1825,(R u49 Z2682 49),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨(R Z986 u81 81),(R (R Z7335 u24 24) u88 88),(R Z986 u81 81),(R Z986 u81 81)⟩,(R u39 Z1984 39),Z2878,(R (R Z4874 u8 8) u72 72)⟩,⟨⟨(R u92 Z1336 92),(R (R Z7655 u24 24) u88 88),(R u92 Z1336 92),(R u92 Z1336 92)⟩,Z2285,(R (R Z3074 u28 28) u64 64),Z5479⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z6806 u24 24) u88 88),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,(R u93 Z1581 93),Z2574,Z3680⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z7015 u64 64) u128 128),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,Z1847,Z2762,(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R Z1038 u88 88),Z7492,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R (R Z2078 u72 72) u103 103),Z2946,(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R u92 Z1390 92),(R (R Z7683 u24 24) u88 88),(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u45 Z2331 45),(R (R Z3182 u61 61) u64 64),(R (R Z5552 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5705,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 (R Z1460 u76 76) 92),(R (R Z7758 u64 64) u128 128),(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,(R u109 Z2420 109),Z3339⟩,⟨⟨(R Z295 u72 72),Z6848,(R Z295 u72 72),(R Z295 u72 72)⟩,(R (R Z1736 u33 33) u42 42),Z2634,Z3826⟩,⟨⟨Z922,(R (R Z7230 u24 24) u88 88),Z922,Z922⟩,Z1869,Z2786,(R (R Z4833 u8 8) u72 72)⟩,⟨⟨(R Z1145 u88 88),(R (R Z7570 u24 24) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2219,Z3018,(R (R Z5176 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5800 u42 42) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1500,Z7797,Z1500,Z1500⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3496⟩,⟨⟨Z459,Z6872,Z459,Z459⟩,(R (R Z1812 u97 97) u103 103),Z2669,Z3879⟩,⟨⟨(R Z962 u17 17),Z7272,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1963,(R Z2838 u103 103),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R u29 Z1255 29),Z7613,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2242,Z3044,(R (R Z5402 u42 42) u106 106)⟩⟩,⟨⟨⟨Z139,Z6755,Z139,Z139⟩,⟨(R u93 Z1534 93),(R (R Z7829 u64 64) u128 128),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2530 49),Z3616⟩,⟨⟨(R u79 Z555 79),Z6913,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1829,(R u113 Z2720 113),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z993,Z7353,Z993,Z993⟩,(R u39 Z2031 39),(R (R Z2890 u88 88) u128 128),(R (R (R (R Z4885 u8 8) u42 42) u72 72) u106 106)⟩,⟨⟨(R u92 Z1345 92),(R (R Z7661 u24 24) u88 88),(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R (R Z2294 u76 76) u106 106),Z3081,(R (R Z5493 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6820 u24 24) u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 (R u79 Z1591 79) 93),(R u49 Z2579 49),Z3735⟩,⟨⟨(R u80 Z712 80),(R (R Z7026 u64 64) u128 128),(R u80 Z712 80),(R u80 Z712 80)⟩,Z1851,Z2769,(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7505 u24 24) u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2083,Z2973,Z5093⟩,⟨⟨(R u92 Z1394 92),Z7733,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u45 Z2338 45),(R (R Z3207 u125 125) u128 128),Z5589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5610 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1412,Z7741,Z1412,Z1412⟩,(R u109 Z2363 109),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z256,(R (R Z6825 u24 24) u88 88),Z256,Z256⟩,Z1606,(R u113 Z2603 113),Z3762⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R (R Z7176 u24 24) u88 88),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,Z1857,Z2774,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z1095,Z7525,Z1095,Z1095⟩,(R (R Z2133 u97 97) u106 106),Z2987,Z5125⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5735 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1468 29),Z7774,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R Z2457 u16 16),Z3385⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z6856,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,(R (R Z1760 u97 97) u106 106),Z2650,Z3855⟩,⟨⟨(R Z930 u81 81),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R Z930 u81 81),(R Z930 u81 81)⟩,(R (R Z1920 u97 97) u103 103),(R u39 Z2807 39),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R Z1172 u24 24),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2225,Z3030,(R (R Z5345 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5849 u42 42) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1506 29),Z7806,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2512 113),Z3506⟩,⟨⟨Z502,(R (R Z6882 u64 64) u128 128),Z502,Z502⟩,Z1818,Z2674,Z3885⟩,⟨⟨Z972,(R (R Z7291 u64 64) u128 128),Z972,Z972⟩,Z1971,Z2846,(R (R (R (R Z4861 u8 8) u42 42) u72 72) u106 106)⟩,⟨⟨(R u93 Z1293 93),(R (R Z7644 u24 24) u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u12 Z2260 12),Z3049,Z5429⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z6767 u24 24) u88 88),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1554 29),(R (R Z7848 u64 64) u128 128),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2552 113),Z3633⟩,⟨⟨(R u12 Z569 12),Z6965,(R u12 Z569 12),(R u12 Z569 12)⟩,Z1834,Z2742,(R (R Z4788 u8 8) u72 72)⟩,⟨⟨(R u92 Z1023 92),Z7371,(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R u39 Z2038 39),(R u113 Z2921 113),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z1358,(R (R Z7668 u24 24) u88 88),Z1358,Z1358⟩,(R u109 Z2314 109),(R u92 Z3093 92),Z5521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5648,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1444 92),Z7746,(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u45 (R u39 Z2384 39) 45),(R Z3263 u125 125)⟩,⟨⟨Z281,Z6840,Z281,Z281⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u113 Z2613 113),Z3773⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R (R Z7214 u64 64) u128 128),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,Z1861,Z2778,(R (R (R (R Z4819 u8 8) u42 42) u72 72) u106 106)⟩,⟨⟨Z1128,(R (R Z7545 u64 64) u128 128),Z1128,Z1128⟩,Z2199,(R Z2996 u106 106),Z5139⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5771 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1484 93),Z7782,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2461 u16 16) u64 64),Z3455⟩,⟨⟨(R u65 Z434 65),Z6861,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1765,Z2654,Z3864⟩,⟨⟨(R Z934 u81 81),Z7251,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1943,Z2820,(R (R Z4845 u8 8) u72 72)⟩,⟨⟨Z1194,(R (R Z7596 u64 64) u128 128),Z1194,Z1194⟩,Z2235,Z3034,Z5387⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5869,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1510 29),(R (R Z7816 u64 64) u128 128),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2523 49),Z3572⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z6904,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,Z1822,Z2678,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R Z983 u81 81),Z7323,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1975,Z2867,(R (R (R (R Z4869 u8 8) u42 42) u72 72) u106 106)⟩,⟨⟨Z1327,(R (R Z7652 u24 24) u88 88),Z1327,Z1327⟩,Z2273,Z3054,Z5452⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z6774,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u29 Z1566 29),(R u113 Z2556 113),Z3644⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z7000 u64 64) u128 128),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,Z1838,Z2751,(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R u92 Z1030 92),Z7383,(R u92 Z1030 92),(R u92 Z1030 92)⟩,Z2068,(R u113 Z2934 113),(R (R Z4900 u8 8) u72 72)⟩,⟨⟨(R Z1384 u28 28),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u109 Z2322 109),(R (R Z3179 u61 61) u64 64),Z5541⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5665 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1452 92),(R (R Z7753 u64 64) u128 128),(R u92 Z1452 92),(R u92 Z1452 92)⟩,(R u109 Z2409 109),Z3328⟩,⟨⟨Z291,Z6845,Z291,Z291⟩,(R u92 (R u80 Z1644 80) 92),(R u113 Z2617 113),Z3800⟩,⟨⟨(R Z907 u17 17),(R (R Z7226 u64 64) u128 128),(R Z907 u17 17),(R Z907 u17 17)⟩,Z1866,Z2782,(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R Z1142 u88 88),Z7552,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2214,Z3005,Z5164⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5788,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1490 93),(R (R Z7790 u64 64) u128 128),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u80 Z2479 80),Z3489⟩,⟨⟨(R u65 Z447 65),(R (R Z6868 u64 64) u128 128),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1800,Z2666,Z3875⟩,⟨⟨(R Z958 u17 17),Z7259,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1956,(R Z2834 u103 103),(R (R Z4850 u8 8) u72 72)⟩,⟨⟨(R Z1198 u88 88),Z7606,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2239,Z3041,(R (R Z5399 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6726,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1531 93),Z7823,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2527 49),Z3613⟩,⟨⟨(R u79 Z550 79),Z6910,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1826,(R u113 Z2708 113),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R Z988 u81 81),(R (R Z7336 u24 24) u88 88),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u39 Z1998 39),(R Z2887 u128 128),(R (R Z4875 u8 8) u72 72)⟩,⟨⟨(R u92 Z1337 92),(R (R Z7658 u24 24) u88 88),(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R (R Z2290 u76 76) u106 106),(R (R Z3075 u28 28) u64 64),(R (R Z5488 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6813,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 (R u79 Z1582 79) 93),Z2575,Z3716⟩,⟨⟨(R u80 Z708 80),Z7017,(R u80 Z708 80),(R u80 Z708 80)⟩,Z1848,Z2763,(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z1042,Z7496,Z1042,Z1042⟩,(R (R Z2079 u72 72) u103 103),Z2957,Z5075⟩,⟨⟨(R u92 Z1391 92),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u45 Z2332 45),Z3202,Z5558⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 (R Z1462 u76 76) 92),(R (R Z7762 u64 64) u128 128),(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,(R u109 (R u79 Z2421 79) 109),Z3352⟩,⟨⟨(R Z297 u72 72),Z6849,(R Z297 u72 72),(R Z297 u72 72)⟩,(R (R Z1737 u33 33) u42 42),Z2637,Z3827⟩,⟨⟨Z925,(R (R Z7231 u24 24) u88 88),Z925,Z925⟩,Z1870,Z2787,(R (R Z4834 u8 8) u72 72)⟩,⟨⟨Z1146,(R (R Z7572 u24 24) u88 88),Z1146,Z1146⟩,Z2220,Z3023,(R (R Z5177 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5801 u42 42) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1501 29),Z7798,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2506 113),Z3498⟩,⟨⟨(R u12 Z460 12),(R (R Z6873 u64 64) u128 128),(R u12 Z460 12),(R u12 Z460 12)⟩,(R (R Z1813 u97 97) u103 103),Z2670,Z3880⟩,⟨⟨Z967,Z7273,Z967,Z967⟩,Z1966,(R Z2839 u103 103),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R u93 Z1281 93),(R (R Z7617 u64 64) u128 128),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2248,Z3045,Z5418⟩⟩,⟨⟨⟨Z141,Z6756,Z141,Z141⟩,⟨(R u93 Z1535 93),(R (R Z7831 u64 64) u128 128),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2532 49),Z3618⟩,⟨⟨(R u79 Z556 79),Z6915,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1830,(R u113 Z2726 113),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z999,Z7354,Z999,Z999⟩,(R u39 Z2032 39),(R (R Z2891 u88 88) u128 128),(R (R (R (R Z4886 u8 8) u42 42) u72 72) u106 106)⟩,⟨⟨(R u92 Z1346 92),(R (R Z7662 u24 24) u88 88),(R u92 Z1346 92),(R u92 Z1346 92)⟩,(R u45 Z2297 45),(R u92 Z3082 92),Z5503⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6821 u24 24) u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1592 93),(R u49 Z2586 49),Z3756⟩,⟨⟨(R Z722 u77 77),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R Z722 u77 77),(R Z722 u77 77)⟩,Z1852,Z2770,(R (R (R (R Z4806 u8 8) u42 42) u72 72) u106 106)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7506 u24 24) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 Z2096 45),Z2976,(R (R Z5095 u42 42) u106 106)⟩,⟨⟨(R u92 Z1395 92),Z7734,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u45 Z2339 45),(R (R Z3208 u125 125) u128 128),Z5598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5618 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1440 92),Z7742,(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u109 Z2364 109),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z265,(R (R Z6826 u24 24) u88 88),Z265,Z265⟩,(R (R (R Z1627 u16 16) u24 24) u28 28),(R u113 Z2604 113),Z3763⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z7182,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,Z1858,Z2775,(R (R Z4813 u8 8) u72 72)⟩,⟨⟨Z1114,(R (R Z7530 u64 64) u128 128),Z1114,Z1114⟩,Z2189,Z2990,Z5135⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5736 u42 42) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1469 29),(R (R Z7775 u64 64) u128 128),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R Z2458 u16 16) u64 64),Z3434⟩,⟨⟨(R u79 Z340 79),Z6857,(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1761 u97 97),Z2651,Z3857⟩,⟨⟨(R Z931 u81 81),Z7248,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1924,Z2815,(R (R Z4839 u8 8) u72 72)⟩,⟨⟨Z1186,Z7588,Z1186,Z1186⟩,Z2229,Z3031,Z5350⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5850 u42 42) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1507 29),(R (R Z7807 u64 64) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2515 113),Z3531⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z6883 u64 64) u128 128),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z1819,Z2675,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z979,Z7307,Z979,Z979⟩,Z1972,Z2852,(R (R Z4864 u8 8) u72 72)⟩,⟨⟨(R u93 Z1299 93),(R (R Z7645 u24 24) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u12 Z2261 12),Z3050,Z5430⟩⟩,⟨⟨⟨Z177,Z6769,Z177,Z177⟩,(R u29 Z1555 29),(R u113 Z2553 113),Z3639⟩,⟨⟨(R u12 Z574 12),(R (R Z6973 u24 24) u88 88),(R u12 Z574 12),(R u12 Z574 12)⟩,Z1835,Z2748,(R (R Z4789 u8 8) u72 72)⟩,⟨⟨(R u92 Z1024 92),(R (R Z7376 u64 64) u128 128),(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z2042,(R u113 Z2927 113),(R (R Z4897 u8 8) u72 72)⟩,⟨⟨Z1360,(R (R Z7671 u24 24) u88 88),Z1360,Z1360⟩,(R u109 Z2315 109),(R u92 Z3094 92),(R (R Z5525 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5654,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u92 Z1446 92),(R (R Z7747 u64 64) u128 128),(R u92 Z1446 92),(R u92 Z1446 92)⟩,(R u45 Z2385 45),Z3319⟩,⟨⟨Z282,Z6841,Z282,Z282⟩,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R u113 Z2614 113),Z3793⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z7215 u24 24) u88 88),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,Z1862,Z2779,(R (R Z4823 u8 8) u72 72)⟩,⟨⟨Z1138,Z7546,Z1138,Z1138⟩,Z2203,(R Z2997 u106 106),(R (R Z5141 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5773 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1485 93),Z7784,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u80 Z2470 80),Z3456⟩,⟨⟨(R u65 Z440 65),(R (R Z6862 u64 64) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u39 Z1770 39),Z2660,Z3866⟩,⟨⟨Z941,(R (R Z7256 u64 64) u128 128),Z941,Z941⟩,Z1948,Z2822,(R (R Z4846 u8 8) u72 72)⟩,⟨⟨(R Z1195 u88 88),Z7597,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2236,Z3035,Z5389⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5872,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1527 93),(R (R Z7817 u64 64) u128 128),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2524 49),Z3574⟩,⟨⟨Z512,(R (R Z6905 u24 24) u88 88),Z512,Z512⟩,Z1823,Z2679,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R Z984 u81 81),Z7326,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1976,Z2869,(R (R Z4872 u8 8) u72 72)⟩,⟨⟨(R Z1330 u28 28),(R (R Z7653 u24 24) u88 88),(R Z1330 u28 28),(R Z1330 u28 28)⟩,Z2274,Z3055,Z5453⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z6794 u24 24) u88 88),(R Z191 u76 76),(R Z191 u76 76)⟩,(R u29 Z1568 29),(R u113 Z2557 113),Z3672⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z7003,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,Z1845,Z2754,(R (R Z4798 u8 8) u72 72)⟩,⟨⟨Z1031,(R (R Z7387 u64 64) u128 128),Z1031,Z1031⟩,Z2070,(R u113 Z2939 113),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R Z1385 u28 28),(R (R Z7678 u24 24) u88 88),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z3180 u61 61) u64 64),Z5547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5679,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1454 92),Z7754,(R u92 Z1454 92),(R u92 Z1454 92)⟩,(R u109 Z2411 109),Z3333⟩,⟨⟨Z292,Z6846,Z292,Z292⟩,(R (R Z1734 u33 33) u42 42),Z2626,Z3813⟩,⟨⟨Z920,(R (R Z7228 u24 24) u88 88),Z920,Z920⟩,Z1867,Z2784,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R Z1143 u88 88),(R (R Z7556 u64 64) u128 128),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2217,Z3006,(R (R Z5174 u42 42) u106 106)⟩⟩,⟨⟨⟨Z87,(R (R Z5796 u42 42) u106 106),Z87,Z87⟩,⟨(R u93 Z1493 93),(R (R Z7793 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2482 u128 128),Z3491⟩,⟨⟨(R u65 Z452 65),Z6869,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1801,Z2667,Z3876⟩,⟨⟨(R Z959 u17 17),Z7266,(R Z959 u17 17),(R Z959 u17 17)⟩,Z1957,(R Z2836 u103 103),(R (R (R (R Z4852 u8 8) u42 42) u72 72) u106 106)⟩,⟨⟨(R Z1199 u88 88),(R (R Z7611 u64 64) u128 128),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2240,Z3042,(R (R Z5400 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6752 u24 24) u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1532 93),Z7824,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2528 49),Z3614⟩,⟨⟨(R u79 Z551 79),Z6911,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1827,(R u113 Z2713 113),(R (R (R (R Z4761 u8 8) u42 42) u72 72) u106 106)⟩,⟨⟨Z989,(R (R Z7341 u24 24) u88 88),Z989,Z989⟩,(R u39 Z2001 39),(R (R Z2888 u88 88) u128 128),(R (R (R (R Z4883 u8 8) u42 42) u72 72) u106 106)⟩,⟨⟨Z1341,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),Z1341,Z1341⟩,(R (R Z2291 u76 76) u106 106),(R (R Z3077 u28 28) u64 64),(R (R Z5490 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6817 u64 64) u128 128),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1583 93),(R u49 Z2577 49),Z3722⟩,⟨⟨(R u80 Z709 80),(R (R Z7021 u64 64) u128 128),(R u80 Z709 80),(R u80 Z709 80)⟩,Z1849,Z2764,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7500 u64 64) u128 128),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R Z2080 u72 72) u103 103),Z2959,(R (R Z5081 u42 42) u106 106)⟩,⟨⟨(R u92 Z1392 92),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R u45 Z2333 45),(R (R Z3205 u125 125) u128 128),Z5584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5715,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 (R Z1463 u76 76) 92),Z7769,(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,(R u109 (R u79 Z2424 79) 109),Z3359⟩,⟨⟨(R Z299 u72 72),Z6850,(R Z299 u72 72),(R Z299 u72 72)⟩,Z1750,Z2645,Z3830⟩,⟨⟨Z926,(R (R Z7232 u24 24) u88 88),Z926,Z926⟩,(R u45 (R u39 Z1873 39) 45),(R u39 Z2795 39),(R (R Z4835 u8 8) u72 72)⟩,⟨⟨(R Z1147 u88 88),(R (R Z7573 u24 24) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2222,Z3026,Z5190⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5815,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1502 29),(R (R Z7802 u64 64) u128 128),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2507 113),Z3500⟩,⟨⟨(R u12 Z470 12),Z6875,(R u12 Z470 12),(R u12 Z470 12)⟩,(R (R Z1814 u97 97) u103 103),Z2671,Z3881⟩,⟨⟨Z968,(R (R Z7277 u64 64) u128 128),Z968,Z968⟩,Z1967,Z2840,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R u93 Z1286 93),Z7618,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u12 Z2249 12),Z3046,Z5419⟩⟩,⟨⟨⟨(R u12 Z150 12),Z6757,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u93 Z1536 93),(R (R Z7832 u64 64) u128 128),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2549 113),Z3619⟩,⟨⟨(R u79 Z557 79),(R (R Z6916 u64 64) u128 128),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1831,(R Z2731 u125 125),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z1005,Z7356,Z1005,Z1005⟩,(R u39 Z2033 39),(R (R Z2892 u88 88) u128 128),(R (R (R (R Z4887 u8 8) u42 42) u72 72) u106 106)⟩,⟨⟨(R u92 Z1347 92),(R (R Z7665 u24 24) u88 88),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u45 Z2298 45),(R u92 Z3087 92),Z5506⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6822 u24 24) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u93 (R u79 Z1593 79) 93),(R u49 Z2590 49),Z3758⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z7153,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,Z1853,Z2771,(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R u93 Z1082 93),(R (R Z7509 u24 24) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2121 109),Z2979,Z5101⟩,⟨⟨(R u92 Z1396 92),Z7735,(R u92 Z1396 92),(R u92 Z1396 92)⟩,(R u109 Z2357 109),(R Z3209 u125 125),Z5599⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18674 ok18674)
