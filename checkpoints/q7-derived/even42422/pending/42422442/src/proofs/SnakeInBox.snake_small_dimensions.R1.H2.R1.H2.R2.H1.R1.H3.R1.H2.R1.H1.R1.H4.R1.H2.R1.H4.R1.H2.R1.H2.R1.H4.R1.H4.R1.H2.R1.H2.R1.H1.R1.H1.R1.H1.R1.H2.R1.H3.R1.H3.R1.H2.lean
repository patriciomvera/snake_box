import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s25094 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 104464276177038) (lf 774704903049543708) (lf 104464276177038) (lf 104464276177038)) (node (lf 1614019) (lf 91268592222216) (lf 1614019) (lf 1614019)) (lf 7986798631)) (node (node (lf 110511187370117) (lf 13087719478) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044936279962468516) (lf 7084360459103108497438) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15906611397) (lf 1228822) (lf 15906611397) (lf 15906611397)) (lf 16443662547)) (node (node (lf 783713206245908614) (lf 756683907470262288) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64325255864341) (lf 7379562415175108132908) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 101166210285606) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 100615985504407) (lf 7822194189957278826520) (lf 100615985504407) (lf 100615985504407)) (node (lf 499763) (lf 138550545711156) (lf 499763) (lf 499763)) (lf 1810589) (lf 3293509))) (node (node (node (lf 7158066364012550996100) (lf 878287699444989976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 7822230220953321111580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768159698950) (lf 90169349013516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 128108474212521)) (node (node (lf 13624270987) (lf 1597518) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 10603839518) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 1343524) (lf 5839167571) (lf 5839167571)) (lf 139104664461493)) (node (node (lf 14161191059) (lf 6715425569931664982032) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 117659287601196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332425) (lf 127556503011396) (lf 53332287332425) (lf 53332287332425)) (lf 3375389)) (node (node (lf 7896026205551422750854) (lf 7896026202248525037592) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 7896107289032050409536) (lf 4094074925) (lf 4094074925)) (lf 123160269340830) (lf 3424599))) (node (node (node (lf 11074183301) (lf 1134996726765027356) (lf 11074183301) (lf 11074183301)) (node (lf 100617059377319) (lf 7896107269240841109532) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166948361) (lf 127552879132686) (lf 48933166948361) (lf 48933166948361)) (lf 68726792429613)) (node (node (lf 95118293082253) (lf 5829855753602429288464) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763625100) (lf 7896026211044618059816) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134704738771155) (lf 1900648) (lf 134704738771155) (lf 134704738771155)) (lf 135805928128694)) (node (node (lf 99516071190675) (lf 1134986279256702992) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091751) (lf 954858784151945262) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008925627905638552) (lf 135255903092846) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211559)) (node (node (lf 84122774184073) (lf 7896161310237346398232) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 123158724870216) (lf 1564735) (lf 1564735)) (lf 1876131) (lf 3514795))) (node (node (node (lf 13355835527) (lf 13087637548) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 756691604051656734) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906121) (lf 108861583835156) (lf 128107668906121) (lf 128107668906121)) (lf 16040935654)) (node (node (lf 43432789794827) (lf 7084252365015470014480) (lf 43432789794827) (lf 43432789794827)) (node (lf 1071961176664227982) (lf 7084333445201925619756) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002017000365523092) (lf 135253218738246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16913268928)) (node (node (lf 7822122132367603810436) (lf 85772107743256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953542169) (lf 7822284277342989189172) (lf 35737953542169) (lf 35737953542169)) (lf 122060556353738) (lf 3506485)) (node (node (lf 1279055281468375052) (lf 7822131141761518780444) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12819226783) (lf 78074452492296) (lf 12819226783) (lf 12819226783)) (lf 7315693605) (lf 3211639)))) (node (node (node (node (lf 1204357) (lf 116561319460899) (lf 1204357) (lf 1204357)) (node (lf 999903581552427150) (lf 94568469331996) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1613893) (lf 127552476479496) (lf 1613893) (lf 1613893)) (lf 15638257863)) (node (node (lf 6198790635083801870468) (lf 12886237248) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044936279962452104) (lf 8264961087021922041886) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 43435743043599) (lf 135249997512726) (lf 43435743043599) (lf 43435743043599)) (lf 1108019665060905138)) (node (node (lf 1224988445433233416) (lf 6715389541134645952528) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93091568025196665124454420) (lf 105564659515436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571270) (lf 129753513033766) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293449)) (node (node (lf 118209782161559) (lf 783709903281045528) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414164371881738282) (lf 109963377180726) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 6510338127) (lf 3457353))) (node (node (node (lf 1409392645) (lf 10939990040) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 9297969746852769595420) (lf 99517413499013) (lf 99517413499013)) (node (lf 963880284776317062) (lf 90169349013516) (lf 963880284776317062) (lf 963880284776317062)) (lf 1049465172316979368)) (node (node (lf 24740957921293) (lf 14227767363) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532857727317475340) (lf 138549069316126) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 118758262374436) (lf 14295916691) (lf 14295916691)) (lf 1135041812513849524)) (node (node (lf 1220629) (lf 98965710602256) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 98967723868206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210438565912) (lf 135253084520516) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3522845)) (node (node (lf 31337759301641) (lf 7379562404179991855128) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107757) (lf 1135012667535769664) (lf 8389107757) (lf 8389107757)) (lf 1585320401457348696) (lf 3277145))) (node (node (node (lf 1105927) (lf 1134993975838007326) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 10469621788) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147973) (lf 107761669537806) (lf 128106595147973) (lf 128106595147973)) (lf 16980484325)) (node (node (lf 10537246853) (lf 6715299469142098378768) (lf 10537246853) (lf 10537246853)) (node (lf 11142328850567594852390) (lf 7896107275837910876200) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134704470319253) (lf 2015350) (lf 134704470319253) (lf 134704470319253)) (lf 1711436585126035516)) (node (node (lf 117110136283283) (lf 123154966773776) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 7896161322331974303790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 8560262136579375169606) (lf 761939) (lf 761939)) (lf 3391789)) (node (node (lf 119309428007063) (lf 8265105198911463276568) (lf 119309428007063) (lf 119309428007063)) (node (lf 532543) (lf 14362001486) (lf 532543) (lf 532543)) (lf 1892515) (lf 3260771))) (node (node (node (lf 1122313) (lf 11678277678) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 7379472335485979164702) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925323) (lf 134150351650836) (lf 1925323) (lf 1925323)) (lf 16040902830)) (node (node (lf 81605370723237347941498886) (lf 9297861653864642740240) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 92487031301390908245950482) (lf 6715425585324827770924) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106488855) (lf 135254426697816) (lf 48934106488855) (lf 48934106488855)) (lf 3187075)) (node (node (lf 7822230220957885309060) (lf 8264852997332330070040) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719541) (lf 900818886755680308) (lf 106115288719541) (lf 106115288719541)) (lf 6510321693) (lf 3359035)) (node (node (lf 10478164998020038557708) (lf 6420223628153316507676) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1441187619047702584) (lf 82472499068936) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443580645) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 878300893047848976) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 783712102304301084) (lf 417827) (lf 417827)) (node (lf 14295834821) (lf 135249057988616) (lf 14295834821) (lf 14295834821)) (lf 16040911015)) (node (node (lf 7379454317793767399558) (lf 954873085252239432) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745468587) (lf 7822284265248361283614) (lf 11745468587) (lf 11745468587)) (node (lf 12322920480632667160590) (lf 108861718052886) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 68727329300565)) (node (node (lf 79724190736521) (lf 8264916043329066860560) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025331) (lf 954857684640317484) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061472918) (lf 9076870032243798425638) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375377)) (node (node (lf 100615985488007) (lf 7084360455804573614104) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 7896161326730020814902) (lf 1564851) (lf 1564851)) (lf 778327) (lf 3408207))) (node (node (node (lf 4630683653) (lf 1135014318682636312) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 8264961085922410414108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 134149814779916) (lf 1646665) (lf 1646665)) (lf 16040960235)) (node (node (lf 95117487743115) (lf 14362894422) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 94569274638376) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 107763280150566) (lf 1744981) (lf 1744981)) (lf 7986896983)) (node (node (lf 29139004497941) (lf 100065222246416) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508519) (lf 8264961095818015064110) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441764553) (lf 130855172161606) (lf 119311441764553) (lf 119311441764553)) (lf 3473695)) (node (node (lf 48929945329673) (lf 8265006119719660945432) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559197) (lf 9298113881832055013440) (lf 12953559197) (lf 12953559197)) (lf 1843423) (lf 3473755))) (node (node (node (lf 2617434119) (lf 11275624488) (lf 2617434119) (lf 2617434119)) (node (lf 8486285992611741450374) (lf 116558702215196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512009) (lf 129751902421006) (lf 13490512009) (lf 13490512009)) (lf 1135037413930598572)) (node (node (lf 1171471) (lf 83572547584016) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 7896161319033439420456) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771093) (lf 127555697705016) (lf 134704738771093) (lf 134704738771093)) (lf 210014640652382)) (node (node (lf 99516071190661) (lf 6420169582758764707864) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 138550143057966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 9076870059731589120088) (lf 680011) (lf 680011)) (lf 3408175)) (node (node (lf 119309428007049) (lf 138548666662936) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228243487) (lf 117661971955796) (lf 4228243487) (lf 4228243487)) (lf 1990851) (lf 3285391))) (node (node (node (lf 79790579942186610048679940) (lf 954870335466537012) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335497) (lf 8264916051025648255006) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663117) (lf 8560027921910960783380) (lf 1663117) (lf 1663117)) (lf 24696963180)) (node (node (lf 96216999387271) (lf 6641539514444890226704) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282388627) (lf 7896017206044386557996) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 101166076067876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260675)) (node (node (lf 47830836387863) (lf 7822176175558769311768) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107875993) (lf 1135006070466002996) (lf 101717107875993) (lf 101717107875993)) (lf 15101305045) (lf 3375425)) (node (node (lf 120958896808076) (lf 7822176177757792567324) (lf 120958896808076) (lf 120958896808076)) (node (lf 12953575609) (lf 101164197019656) (lf 12953575609) (lf 12953575609)) (lf 15906676933) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 10939924496) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 9297942725255005323292) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 7969885227341442498568) (lf 1630279) (lf 1630279)) (lf 9076870068535266164902)) (node (node (lf 9597722763) (lf 116561319460942) (lf 9597722763) (lf 9597722763)) (node (lf 15772016811) (lf 9298059819944828796958) (lf 15772016811) (lf 15772016811)) (node (lf 1646737) (lf 8560181045397803286550) (lf 1646737) (lf 1646737)) (lf 139104664576213)) (node (node (lf 1543675923) (lf 783705505234534416) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 7896161321232462676012) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603545) (lf 127555697705016) (lf 48934106603545) (lf 48934106603545)) (lf 3178773)) (node (node (lf 6715326495144419672198) (lf 98966247473176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575925) (lf 117659958689846) (lf 4362575925) (lf 4362575925)) (lf 778271) (lf 3342675))) (node (node (node (lf 11074084997) (lf 954870333855924252) (lf 11074084997) (lf 11074084997)) (node (lf 30239724199943) (lf 7822284264148849655836) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333745223) (lf 1163278) (lf 57730333745223) (lf 57730333745223)) (lf 8389501035)) (node (node (lf 11610988683) (lf 16912769148) (lf 11610988683) (lf 11610988683)) (node (lf 1062952877763674276) (lf 7084360464600666636328) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135043605) (lf 1507384) (lf 64327135043605) (lf 64327135043605)) (lf 135805995245751)) (node (node (lf 46731190509573) (lf 105562780467216) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104730989123407855638) (lf 7822284274044454305838) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622493337) (lf 130856380121176) (lf 123709622493337) (lf 123709622493337)) (lf 3195173)) (node (node (lf 10330573011789929414664) (lf 9298059816646293913624) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16980091061) (lf 138551351017536) (lf 16980091061) (lf 16980091061)) (lf 1892581) (lf 3408225))) (node (node (node (lf 11208302727) (lf 900827139401121836) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 123155772080156) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 8781695092272004923406) (lf 128106595131529) (lf 128106595131529)) (lf 909359)) (node (node (lf 25840603766799) (lf 6346382602065745772560) (lf 25840603766799) (lf 25840603766799)) (node (lf 855780147877691534) (lf 8265105207707556298792) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406084) (lf 129755526299716) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980385985)) (node (node (lf 117108525670533) (lf 702645109988229144) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813337) (lf 100067638165556) (lf 31339772813337) (lf 31339772813337)) (lf 1810635) (lf 3375413)) (node (node (lf 7969822186296669536392) (lf 6715326497336932417564) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575599) (lf 123159664394326) (lf 12953575599) (lf 12953575599)) (lf 7852597349) (lf 3482023))) (node (node (node (lf 110511187370119) (lf 864791188308672547) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160357) (lf 7822203200455068467230) (lf 128105521160357) (lf 128105521160357)) (node (lf 1613965) (lf 7969822183543728963604) (lf 1613965) (lf 1613965)) (lf 7986913395)) (node (node (lf 6420178585566483398790) (lf 86871082516496) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 819749695416352812) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 130852890460196) (lf 119311441748119) (lf 119311441748119)) (lf 3416479)) (node (node (lf 87421443301523) (lf 9297915701458217795608) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288604825) (lf 9298113875234985246772) (lf 106115288604825) (lf 106115288604825)) (lf 1810645) (lf 3522881)) (node (node (lf 1288081174635470870) (lf 6420241642551826022428) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 565315) (lf 127552476479496) (lf 565315) (lf 565315)) (lf 15369543845) (lf 3539325))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122056462221454) (lf 7822194192156302082076) (lf 122056462221454) (lf 122056462221454)) (node (lf 1630403) (lf 107761266884616) (lf 1630403) (lf 1630403)) (lf 6912794663)) (node (node (lf 92919001391241) (lf 105558351282211) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044928033423917192) (lf 810734799580200990) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906414733) (lf 108861718052886) (lf 15906414733) (lf 15906414733)) (lf 16443662515)) (node (node (lf 783713206178758790) (lf 7822176171160722800656) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93089501971846011145191444) (lf 864785691690139692) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164759) (lf 107763280150566) (lf 135804116164759) (lf 135804116164759)) (lf 3383707)) (node (node (lf 118208171548823) (lf 94568200896536) (lf 118208171548823) (lf 118208171548823)) (node (lf 499755) (lf 864791189248278582) (lf 499755) (lf 499755)) (lf 16980353181) (lf 3342661))) (node (node (node (lf 872488965) (lf 878296495538143256) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 7896017197248293535772) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 1146892) (lf 127008023060679) (lf 127008023060679)) (lf 128108541542600)) (node (node (lf 909820592747806859) (lf 138546787237955) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 59926403915789) (lf 116558836432926) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 101166076067876) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 139104664330421)) (node (node (lf 12013723795) (lf 7084360451406527102992) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 123156845821996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287332377) (lf 129755526299716) (lf 53332287332377) (lf 53332287332377)) (lf 3391773)) (node (node (lf 1253401) (lf 8264961083723387158552) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 109964048269376) (lf 4094074909) (lf 4094074909)) (lf 1843297) (lf 3473751))) (node (node (node (lf 13221666949) (lf 10940039198) (lf 13221666949) (lf 13221666949)) (node (lf 96218610196615) (lf 109961632350236) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259970569) (lf 130851414065166) (lf 57729259970569) (lf 57729259970569)) (lf 16980484331)) (node (node (lf 10537279629) (lf 6198790635077291409424) (lf 10537279629) (lf 10537279629)) (node (lf 1433647) (lf 8264961092519480180776) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 1933420) (lf 119311307530389) (lf 119311307530389)) (lf 135805122822326)) (node (node (lf 117108257235091) (lf 116557896908816) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 963865983540903982) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008925627905540248) (lf 7969885260326791331908) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3260711)) (node (node (lf 101715094462613) (lf 8265096191712208519192) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592311) (lf 138551887888456) (lf 4362592311) (lf 4362592311)) (lf 1925351) (lf 3539297))) (node (node (node (lf 11208417415) (lf 1135001672419213347) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 8264898036627138740254) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 118757188632596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 131407344877742)) (node (node (lf 25840603750407) (lf 702640711941718032) (lf 25840603750407) (lf 25840603750407)) (node (lf 8781505959233624260750) (lf 7822203208151649861676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834291348) (lf 127557845188696) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1835200)) (node (node (lf 7822230220957885309074) (lf 9297861658262689251352) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339638497305) (lf 7896071253637961613364) (lf 31339638497305) (lf 31339638497305)) (lf 1810525) (lf 3424567)) (node (node (lf 1279072873654419468) (lf 8264852999531353325596) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1581121) (lf 78074452492296) (lf 1581121) (lf 1581121)) (lf 7852564549) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 878285499884830736) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 9297933718055750565916) (lf 303139) (lf 303139)) (node (lf 11953940559313576148996) (lf 129751499767816) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15638257831)) (node (node (lf 7379382255801213173892) (lf 12885450816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 100066161770526) (lf 1400875) (lf 1400875)) (node (lf 61028197556239) (lf 91269531746326) (lf 61028197556239) (lf 61028197556239)) (lf 2007157)) (node (node (lf 149534722342924) (lf 7084324422609508073488) (lf 149534722342924) (lf 149534722342924)) (node (lf 93091568025198314593222676) (lf 9298023798844391161900) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8191327264458147414166) (lf 130853024677926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178765)) (node (node (lf 100615985488019) (lf 8264925054926368129048) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 954863182198456374) (lf 1564861) (lf 1564861)) (lf 794719) (lf 3244363))) (node (node (node (lf 2483134469) (lf 10201096216) (lf 2483134469) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 7084369465202851627036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035937878814244998) (lf 91268860657676) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 128108541313192)) (node (node (lf 24740957888517) (lf 14228676692) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068532865973856059404) (lf 7084324435803647606824) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16309215443) (lf 127554355527716) (lf 16309215443) (lf 16309215443)) (lf 1103514964915290292)) (node (node (lf 29139004465171) (lf 9297969740255699828752) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 7084369475098456277038) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691760790363645214744) (lf 118760544075846) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3359007)) (node (node (lf 48929945346057) (lf 864774696573861912) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107741) (lf 7896161332227578953792) (lf 8389107741) (lf 8389107741)) (lf 193520556818524) (lf 3359067))) (node (node (node (lf 1006706695) (lf 878296496611885096) (lf 1006706695) (lf 1006706695)) (node (lf 127005338427527) (lf 1134992876326469660) (lf 127005338427527) (lf 127005338427527)) (node (lf 110514274869385) (lf 108861181181966) (lf 110514274869385) (lf 110514274869385)) (lf 139104127590573)) (node (node (lf 11610988677) (lf 7084234350616960499728) (lf 11610988677) (lf 11610988677)) (node (lf 11142328842320922066958) (lf 109962437656616) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 134705007239381) (lf 107764488110136) (lf 134705007239381) (lf 134705007239381)) (lf 16980549869)) (node (node (lf 86321931657349) (lf 138548129792016) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925142) (lf 116559910174766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 8781623065464292442182) (lf 761931) (lf 761931)) (lf 3440941)) (node (node (lf 101715094446217) (lf 117657945423896) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309039) (lf 1135024762163740750) (lf 4228309039) (lf 4228309039)) (lf 1990891) (lf 3309923))) (node (node (node (lf 22541666230281) (lf 13087653934) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999369) (lf 774706002561171486) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663115) (lf 90169885884436) (lf 1663115) (lf 1663115)) (lf 131407344877742)) (node (node (lf 87420906365067) (lf 6198817656675055681552) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282405043) (lf 7084360466799689891884) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254295) (lf 134155988795496) (lf 65426915254295) (lf 65426915254295)) (lf 3195139)) (node (node (lf 1237015) (lf 86871619387416) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 109963242962996) (lf 101717107974297) (lf 101717107974297)) (lf 8389369941) (lf 3391803)) (node (node (lf 103364630315148) (lf 6641584557038233780252) (lf 103364630315148) (lf 103364630315148)) (node (lf 175926223028284) (lf 90169080578056) (lf 175926223028284) (lf 175926223028284)) (lf 15638241477) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 819734300642795536) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 7822203199355556839452) (lf 1351843) (lf 1351843)) (node (lf 15369674949) (lf 7305793433487435923464) (lf 15369674949) (lf 15369674949)) (lf 16577781959)) (node (node (lf 7379454317793767399556) (lf 13422362691) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611234443) (lf 105563719991326) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879339945998) (lf 118757322850326) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 68727329300533)) (node (node (lf 9731956873) (lf 94567664025616) (lf 9731956873) (lf 9731956873)) (node (lf 134702322573461) (lf 963864884029276204) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 107764488110136) (lf 1777753) (lf 1777753)) (lf 3408145)) (node (node (lf 118208171532423) (lf 810731501045317656) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 116560447045686) (lf 1564843) (lf 1564843)) (lf 6376054815) (lf 3457359))) (node (node (node (lf 4630814725) (lf 878294296783290396) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 100066027552796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 135249326424076) (lf 48933166964805) (lf 48933166964805)) (lf 16040943787)) (node (node (lf 9731940491) (lf 1135024762163740739) (lf 9731940491) (lf 9731940491)) (node (lf 130304812884133) (lf 783718699374067752) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327403610181) (lf 108862791794726) (lf 64327403610181) (lf 64327403610181)) (lf 7986798679)) (node (node (lf 46731190542357) (lf 9297978747454954586128) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508503) (lf 100067235512366) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441764505) (lf 134153707094086) (lf 119311441764505) (lf 119311441764505)) (lf 3490079)) (node (node (lf 48932092846101) (lf 105563317338136) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980123837) (lf 8265105220901695832128) (lf 16980123837) (lf 16980123837)) (lf 1843421) (lf 3539291))) (node (node (node (lf 4765048839) (lf 1135014319756378152) (lf 4765048839) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 9298113862040845713436) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 130851414065166) (lf 128106595147913) (lf 128106595147913)) (lf 1957999)) (node (node (lf 17043571204107) (lf 9297843639466133225488) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403384971431) (lf 8265096200508301541416) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206597) (lf 108864805060676) (lf 134705007206597) (lf 134705007206597)) (lf 210014640521278)) (node (node (lf 117108257235077) (lf 6641530511643681980440) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 7084369478396991160372) (lf 1515577) (lf 1515577)) (lf 1558297154291384394) (lf 3457327)) (node (node (lf 828746454143238280) (lf 6198817663272125448220) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516143) (lf 9298122900026426048596) (lf 516143) (lf 516143)) (lf 1990819) (lf 3375473))) (node (node (node (lf 79791760605869319544422404) (lf 12080021539) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128105521160359) (lf 94568603549726) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906463941) (lf 101165002326036) (lf 15906463941) (lf 15906463941)) (lf 24696963176)) (node (node (lf 96217938927759) (lf 7084261372214724771856) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308953267) (lf 98967589650476) (lf 16308953267) (lf 16308953267)) (node (lf 103366625961301253300994070) (lf 108862657576996) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3293443)) (node (node (lf 47832447000599) (lf 7895963151853741735960) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703145) (lf 7896161325630509187124) (lf 106115288703145) (lf 106115288703145)) (lf 1843421) (lf 3408193)) (node (node (lf 990895282651824268) (lf 7895963154052764991516) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559225) (lf 107761266884616) (lf 12953559225) (lf 12953559225)) (lf 15906676901) (lf 3441021)))) (node (node (node (node (lf 1597579) (lf 9664225296) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 6715425576528734748700) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 8560181037701221892104) (lf 47834058006599) (lf 47834058006599)) (lf 7047028777)) (node (node (lf 11476770955) (lf 117653516173347) (lf 11476770955) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 954849988058923038) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1843345) (lf 8560262110191096102934) (lf 1843345) (lf 1843345)) (lf 139104664576181)) (node (node (lf 3422724115) (lf 7822203192758487072784) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025317) (lf 116559775957036) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348809) (lf 135252279214136) (lf 53332287348809) (lf 53332287348809)) (lf 3277077)) (node (node (lf 7896026205551489900690) (lf 9297969744653746339864) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575917) (lf 123157516910646) (lf 4362575917) (lf 4362575917)) (lf 15101321431) (lf 3391829))) (node (node (node (lf 13221568645) (lf 10940022812) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 7896071240443822080028) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 101164599672846) (lf 48933166964745) (lf 48933166964745)) (lf 68726792478765)) (node (node (lf 86321394720901) (lf 16912449603) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062944631225090188) (lf 810740297138339880) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632900) (lf 1605700) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 135805189939383)) (node (node (lf 46732801187861) (lf 109960827043856) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 105564793733166) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311307448473) (lf 134154915053656) (lf 119311307448473) (lf 119311307448473)) (lf 3260709)) (node (node (lf 10330573028832560988180) (lf 1008889885857792024) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12684992669) (lf 13422411848) (lf 12684992669) (lf 12684992669)) (lf 1925349) (lf 3440993))) (node (node (node (lf 13355786375) (lf 107213927071788) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 138548935098396) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638143177) (lf 1212436) (lf 15638143177) (lf 15638143177)) (lf 7449731119)) (node (node (lf 43432789811215) (lf 6420169578360718196752) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176664260774) (lf 117659019165736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8117540287063797563540) (lf 118760544075846) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2064608)) (node (node (lf 117110136348821) (lf 7822122132363240767512) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558553) (lf 9297978767246163886132) (lf 35737953558553) (lf 35737953558553)) (lf 1827027) (lf 3391797)) (node (node (lf 972878684850667656) (lf 7084261378811794538524) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575583) (lf 138552827412566) (lf 12953575583) (lf 12953575583)) (lf 7047258181) (lf 3178869))) (node (node (node (lf 110512261111943) (lf 954870335600754742) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447385737) (lf 8264925058224903012382) (lf 128104447385737) (lf 128104447385737)) (node (lf 1941725) (lf 8560117993903508357140) (lf 1941725) (lf 1941725)) (lf 7852679219)) (node (node (lf 711647915559436422) (lf 6346436645261274316816) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638579237) (lf 7822239236948668891180) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110881943) (lf 134151425392676) (lf 122610110881943) (lf 122610110881943)) (lf 3449251)) (node (node (lf 100615582834835) (lf 6641602569237720039448) (lf 100615582834835) (lf 100615582834835)) (node (lf 864792845495992488) (lf 8265105214304626065460) (lf 864792845495992488) (lf 864792845495992488)) (lf 16980353237) (lf 3547567)) (node (node (lf 1288081174635470862) (lf 6641602571436743295004) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 581699) (lf 129751499767816) (lf 581699) (lf 581699)) (lf 7047274535) (lf 3359103))))) (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 122058542669974) (lf 7895981168451274506268) (lf 122058542669974) (lf 122058542669974)) (node (lf 1663171) (lf 108860778528776) (lf 1663171) (lf 1663171)) (lf 16040927463)) (node (node (lf 110511187435657) (lf 954870336271843392) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560118005452542083208) (lf 98966650126366) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1062970471896088716) (lf 118757322850326) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16577880275)) (node (node (lf 1187857) (lf 92368640737296) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 7822284272944942678060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068487) (lf 118758396592166) (lf 135804653068487) (lf 135804653068487)) (lf 3178761)) (node (node (lf 100615582834823) (lf 9297933715856727310360) (lf 100615582834823) (lf 100615582834823)) (node (lf 516139) (lf 7822284278442500816950) (lf 516139) (lf 516139)) (lf 1826911) (lf 3162439))) (node (node (node (lf 2483101701) (lf 900827138058944536) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552453) (lf 8264952078723155656732) (lf 95119098552453) (lf 95119098552453)) (node (lf 118210990497927) (lf 101164465455116) (lf 118210990497927) (lf 118210990497927)) (lf 128108541542568)) (node (node (lf 1155085) (lf 14227767331) (lf 1155085) (lf 1155085)) (node (lf 11068316684945203691532) (lf 117658348077086) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430150867) (lf 107763145932836) (lf 14430150867) (lf 14430150867)) (lf 1135041812513980628)) (node (node (lf 14161207443) (lf 810727102998806544) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 138550008840236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972287513) (lf 130855037943876) (lf 48933972287513) (lf 48933972287513)) (lf 3440925)) (node (node (lf 13745439023113) (lf 100065759117336) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 954868679756595264) (lf 8389107765) (lf 8389107765)) (lf 1585320401457348696) (lf 3490135))) (node (node (node (lf 13221798021) (lf 10603749406) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707719) (lf 954848888547295260) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745161) (lf 90169483231246) (lf 57730333745161) (lf 57730333745161)) (lf 139104127639725)) (node (node (lf 11611021453) (lf 6346364587667236257808) (lf 11611021453) (lf 11611021453)) (node (lf 61026049777679) (lf 100066832859176) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470319301) (lf 1949806) (lf 134704470319301) (lf 134704470319301)) (lf 2072701)) (node (node (lf 99516339626131) (lf 9298113855443775946768) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 1008901980485697582) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627771322520) (lf 8560181070686570725444) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3326247)) (node (node (lf 119307280507029) (lf 116558433779736) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592303) (lf 963886874261880910) (lf 4362592303) (lf 4362592303)) (lf 1990887) (lf 3162467))) (node (node (node (lf 13355901063) (lf 95668451000366) (lf 13355901063) (lf 13355901063)) (node (lf 31338833158153) (lf 92369580261406) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 127553281785876) (lf 1663051) (lf 1663051)) (lf 131407344877742)) (node (node (lf 43432789794823) (lf 7822122127965194256400) (lf 43432789794823) (lf 43432789794823)) (node (lf 1466419) (lf 8264925065921484406828) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 129756868477016) (lf 1761367) (lf 1761367)) (lf 16913268928)) (node (node (lf 7822230218758660702340) (lf 6346391613663047041048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953443865) (lf 105565196386356) (lf 35737953443865) (lf 35737953443865)) (lf 6510321749) (lf 3211577)) (node (node (lf 1279072875734867988) (lf 86871887822876) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1441187619047702584) (lf 81372987424776) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 6778560549) (lf 3277175)))) (node (node (node (node (lf 1597573) (lf 774698303698001936) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 6715398554930970476572) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 130851011411976) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577847527)) (node (node (lf 7379454313395251101828) (lf 1135012667535679552) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154485291) (lf 7379562407478526738462) (lf 3154485291) (lf 3154485291)) (node (lf 61028197523471) (lf 101165136543766) (lf 61028197523471) (lf 61028197523471)) (lf 68727329415253)) (node (node (lf 149534722342920) (lf 774698305979777040) (lf 149534722342920) (lf 149534722342920)) (node (lf 101716973740197) (lf 900814488709169196) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 135251071254566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244301)) (node (node (lf 118208171532435) (lf 95667712540696) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 1008906378532208694) (lf 1548467) (lf 1548467)) (lf 6510338079) (lf 3293515))) (node (node (node (lf 4630618117) (lf 13087473688) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 7822239228152575868956) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466154191170060422) (lf 107761535320076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 128108407095464)) (node (node (lf 9887652990688889487364) (lf 1135023662652096579) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11068532865973856010252) (lf 774711500119310376) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14430134419) (lf 1359910) (lf 14430134419) (lf 14430134419)) (lf 1135041811574325428)) (node (node (lf 46731190509587) (lf 819734302253563920) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 7822239238048180518958) (lf 1499191) (lf 1499191)) (node (lf 12691792317210304249880) (lf 127556637229126) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3408159)) (node (node (lf 48932092846103) (lf 7822284261949826400280) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559221) (lf 8265096213702441074752) (lf 12953559221) (lf 12953559221)) (lf 193520556818520) (lf 3391835))) (node (node (node (lf 2617319431) (lf 878301994170105896) (lf 2617319431) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 7896161312436369653788) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564270279) (lf 118756785979406) (lf 14564270279) (lf 14564270279)) (lf 15906676909)) (node (node (lf 11611119757) (lf 684626313432203280) (lf 11611119757) (lf 11611119757)) (node (lf 11142328850567594852366) (lf 1008898681950814248) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510599237781) (lf 108863999754296) (lf 121510599237781) (lf 121510599237781)) (lf 16980549821)) (node (node (lf 99516339658901) (lf 5829873772398985314328) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076626847213796245654) (lf 117659421818926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 9076843028238220197958) (lf 778323) (lf 778323)) (lf 3457325)) (node (node (lf 119307280490633) (lf 9298122867041077215256) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309023) (lf 15033172046) (lf 4228309023) (lf 4228309023)) (lf 1925315) (lf 3178857))) (node (node (node (lf 40133852274697) (lf 864790088797028387) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168335525) (lf 7822194193255813709854) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663173) (lf 7231862348601457147924) (lf 1663173) (lf 1663173)) (lf 7449976937)) (node (node (lf 96216999387275) (lf 6346391609265000529936) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148170899) (lf 810742496161595436) (lf 12148170899) (lf 12148170899)) (node (lf 65426781003799) (lf 135255768875116) (lf 65426781003799) (lf 65426781003799)) (lf 3219847)) (node (node (lf 17044108140563) (lf 9297870665461944008728) (lf 17044108140563) (lf 17044108140563)) (node (lf 106115288719529) (lf 963869282075787316) (lf 106115288719529) (lf 106115288719529)) (lf 6241820701) (lf 3522875)) (node (node (lf 120956816359564) (lf 6715371533333206204444) (lf 120956816359564) (lf 120956816359564)) (node (lf 175926223028280) (lf 91268592222216) (lf 175926223028280) (lf 175926223028280)) (lf 15638241445) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 900827137522073616) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 7895990175650529263644) (lf 1368227) (lf 1368227)) (node (lf 14295801989) (lf 7969876220142187741192) (lf 14295801989) (lf 14295801989)) (lf 16577781927)) (node (node (lf 1006739467) (lf 13423370312) (lf 1006739467) (lf 1006739467)) (node (lf 15772000427) (lf 7822320294045380313118) (lf 15772000427) (lf 15772000427)) (node (lf 12322920488879339913230) (lf 129752439291926) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 68727329169461)) (node (node (lf 9731940489) (lf 9297933711458680799248) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447589) (lf 1008900880974069804) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 108863999754296) (lf 53332287348821) (lf 53332287348821)) (lf 3457297)) (node (node (lf 118209782210711) (lf 7896017195049270280216) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 9298113876334496874550) (lf 1466539) (lf 1466539)) (lf 778319) (lf 3490127))) (node (node (node (lf 9463472261) (lf 783715955829489692) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 9297978754052024352796) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 81373390077966) (lf 57729259987013) (lf 57729259987013)) (lf 1071986469458493610)) (node (node (lf 95118293049483) (lf 15033172035) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739076749) (lf 8264925063722461151272) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 118758396592166) (lf 48933972254741) (lf 48933972254741)) (lf 7986667575)) (node (node (lf 46732801155093) (lf 864770298527350800) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633258007) (lf 7379562416274619760686) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622509721) (lf 127557845188696) (lf 123709622509721) (lf 123709622509721)) (lf 3522847)) (node (node (lf 48932092846089) (lf 9298023787849274884120) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 117660629778496) (lf 12685058221) (lf 12685058221)) (lf 1843417) (lf 3318163))) (node (node (node (lf 9597689991) (lf 783720904101576748) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 117658213859356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 8781532962685419290638) (lf 15638012101) (lf 15638012101)) (lf 7449927759)) (node (node (lf 17043571204103) (lf 5829873768000938803216) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403384971407) (lf 116559507521576) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330671253) (lf 118760409858116) (lf 121510330671253) (lf 121510330671253)) (lf 210014103650366)) (node (node (lf 117110136316053) (lf 6715317487938654404632) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558581) (lf 819754093462863924) (lf 35737953558581) (lf 35737953558581)) (lf 1827037) (lf 3506479)) (node (node (lf 972861642219094152) (lf 6346391615862070296604) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516127) (lf 123159530176596) (lf 516127) (lf 516127)) (lf 1597603) (lf 3408241))) (node (node (node (lf 84122371432583) (lf 12080930868) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402121) (lf 6641611579735509680158) (lf 128104447402121) (lf 128104447402121)) (node (lf 1810629) (lf 7231952420594004721684) (lf 1810629) (lf 1810629)) (lf 24696946792)) (node (node (lf 96217938911371) (lf 711647911196475408) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308920467) (lf 9297969755648862617644) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151126) (lf 118758262374436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3318163)) (node (node (lf 47830836371475) (lf 8264898033328603856920) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288703129) (lf 8265096207105371308084) (lf 106115288703129) (lf 106115288703129)) (lf 16980386013) (lf 3473729)) (node (node (lf 1302559) (lf 8264898035527627112476) (lf 1302559) (lf 1302559)) (node (lf 106115624304824) (lf 108860778528776) (lf 106115624304824) (lf 106115624304824)) (lf 16443547845) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 13087408144) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 7084360458003596869660) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630151012359) (lf 8560262102494514708488) (lf 56630151012359) (lf 56630151012359)) (lf 13282128667113555558440)) (node (node (lf 13624254603) (lf 1335374) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 963857187447881758) (lf 1417261) (lf 1417261)) (node (lf 15034024080) (lf 9076843001849941131286) (lf 15034024080) (lf 15034024080)) (lf 134706483601589)) (node (node (lf 10134659219) (lf 8264925050528321617936) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 9298113870836938735660) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348761) (lf 108864805060676) (lf 53332287348761) (lf 53332287348761)) (lf 3424537)) (node (node (lf 7896026202252887867526) (lf 7084369463003828371480) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575901) (lf 138550679928886) (lf 4362575901) (lf 4362575901)) (lf 15101321375) (lf 3424597))) (node (node (node (lf 10000375941) (lf 10469531676) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 105563585773596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 107761669537806) (lf 57729259986953) (lf 57729259986953)) (lf 8389501029)) (node (node (lf 95117487743109) (lf 16913031292) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763674252) (lf 98967321215016) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762089264516544363790356) (lf 1622086) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 135805928259798)) (node (node (lf 83418980840614172431630340) (lf 954842291477528592) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 900815588220796974) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622395033) (lf 135254426697816) (lf 123709622395033) (lf 123709622395033)) (lf 3309861)) (node (node (lf 10330573028832560988168) (lf 10201186328) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16980091053) (lf 116561655005256) (lf 16980091053) (lf 16980091053)) (lf 1990885) (lf 3473761))) (node (node (node (lf 10134610055) (lf 954870334929666092) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241189) (lf 6420223629252828135454) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564270217) (lf 101165002326036) (lf 14564270217) (lf 14564270217)) (lf 7449960495)) (node (node (lf 43433863553039) (lf 6641530507245635469328) (lf 43433863553039) (lf 43433863553039)) (node (lf 1071952929991475342) (lf 123156577386536) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834406036) (lf 127556637229126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2064576)) (node (node (lf 117110136283269) (lf 7895909108658213191704) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772715033) (lf 7379562419573154644020) (lf 31339772715033) (lf 31339772715033)) (lf 1827019) (lf 3424565)) (node (node (lf 972878684850651272) (lf 7379409283991684235292) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819292335) (lf 138553498501216) (lf 12819292335) (lf 12819292335)) (lf 7047258149) (lf 3228021))) (node (node (node (lf 84122371432581) (lf 12215148598) (lf 84122371432581) (lf 84122371432581)) (node (lf 128105521160329) (lf 95668115193886) (lf 128105521160329) (lf 128105521160329)) (node (lf 1810573) (lf 9003056024455457079316) (lf 1810573) (lf 1810573)) (lf 7986896979)) (node (node (lf 783705509597364358) (lf 6420223621556246741008) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638464533) (lf 7896026213243641315372) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 8560262117887677497380) (lf 135804250415255) (lf 135804250415255)) (lf 3482023)) (node (node (lf 118207768879251) (lf 7084324427007554584600) (lf 118207768879251) (lf 118207768879251)) (node (lf 833265998702641304) (lf 117659824472116) (lf 833265998702641304) (lf 833265998702641304)) (lf 14832803997) (lf 3178821)) (node (node (lf 10551960982613777367054) (lf 6715389547731715719196) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 614467) (lf 90169080578056) (lf 614467) (lf 614467)) (lf 7986864231) (lf 3383707))))) (node (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 122058542669966) (lf 8264916049926136627228) (lf 122058542669966) (lf 122058542669966)) (node (lf 1728707) (lf 118756383326216) (lf 1728707) (lf 1728707)) (lf 16577798375)) (node (node (lf 110512261243017) (lf 963875879145439267) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044936279962468488) (lf 9297969747952281223198) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028197556295) (lf 127553416003606) (lf 61028197556295) (lf 61028197556295)) (lf 16309182643)) (node (node (lf 9346855575561) (lf 6641602564839673528336) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593337364) (lf 7896071249239915102252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 127554489745446) (lf 135804116066455) (lf 135804116066455)) (lf 3211529)) (node (node (lf 118207768879239) (lf 6641611576436974796824) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 105565330604086) (lf 417835) (lf 417835)) (lf 6510338135) (lf 3342663))) (node (node (node (lf 4630585349) (lf 107212584894488) (lf 4630585349) (lf 4630585349)) (node (lf 125905692598437) (lf 98966515908636) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575462789314) (lf 129751768203276) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1049465172316979368)) (node (node (lf 15944059559947) (lf 14228414548) (lf 15944059559947) (lf 15944059559947)) (node (lf 11068532865973856059428) (lf 123155906297886) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16309199059) (lf 108862657576996) (lf 16309199059) (lf 16309199059)) (lf 1135041812513980596)) (node (node (lf 945853788350218387) (lf 7822230214356251344912) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002839869819446395028) (lf 810743595673223214) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287234073) (lf 134153572876356) (lf 53332287234073) (lf 53332287234073)) (lf 3490077)) (node (node (lf 48929945346069) (lf 9297978751853001097240) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094009373) (lf 12885540928) (lf 4094009373) (lf 4094009373)) (lf 1585320401457348696) (lf 3211609))) (node (node (node (lf 7231862348606289805445) (lf 13087522846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059360903) (lf 963856087936253980) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532535098123517960) (lf 101164599672846) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 15906726061)) (node (node (lf 95118293049477) (lf 6641512492847125954576) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142112669538808283150) (lf 105564391079976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 117112149942421) (lf 1998964) (lf 117112149942421) (lf 117112149942421)) (lf 1711436585662906428)) (node (node (lf 117108525670547) (lf 117657408552976) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 11677581358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 8560262135479863541828) (lf 778333) (lf 778333)) (lf 3162411)) (node (node (lf 101715094462601) (lf 9298113859841822457880) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592287) (lf 14227767374) (lf 4362592287) (lf 4362592287)) (lf 1892547) (lf 3228003))) (node (node (node (lf 13356032135) (lf 954870335063883822) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999397) (lf 6641602572536254922782) (lf 57728185999397) (lf 57728185999397)) (node (lf 12175328513094792527882) (lf 130851816718356) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16040935598)) (node (node (lf 43433863667727) (lf 85771570872336) (lf 43433863667727) (lf 43433863667727)) (node (lf 3691421747) (lf 95669054717996) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 130856380121176) (lf 65426915254343) (lf 65426915254343)) (lf 3162371)) (node (node (lf 7822230220957683957892) (lf 6715326495137909162008) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11511025036863824265240) (lf 9298023803242437673012) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 8389402717) (lf 3277113)) (node (node (lf 1279072875734867980) (lf 9297870667660967264284) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1441187619047702584) (lf 82472499068936) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906709733) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 878296495001272336) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 7084333436405832597532) (lf 352291) (lf 352291)) (node (lf 11953940565910645915652) (lf 134149546344456) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040911047)) (node (node (lf 7379454317793297612932) (lf 109964249645128) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 90068884478223274941366282) (lf 864777995108745246) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322920488879339946054) (lf 107762206408726) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 68727329415221)) (node (node (lf 149534722326536) (lf 7822194185559232315408) (lf 149534722326536) (lf 149534722326536)) (node (lf 101716973740181) (lf 109962706092076) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 8781695105466144456742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244303)) (node (node (lf 118209782145171) (lf 6715425574329711493144) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 12214452278) (lf 1548459) (lf 1548459)) (lf 6376054863) (lf 3359055))) (node (node (node (lf 2483200005) (lf 1134990677303123992) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 7896026204447548293148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 108861046964236) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7449976939)) (node (node (lf 86321394720907) (lf 14362001475) (lf 86321394720907) (lf 86321394720907)) (node (lf 95119232770189) (lf 7822194198753371848744) (lf 95119232770189) (lf 95119232770189)) (node (lf 8929188018558074372242) (lf 101166210285606) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2023543)) (node (node (lf 15944596496389) (lf 7822239221555506102288) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772698647) (lf 7896026214343152943150) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509781) (lf 129755660517446) (lf 123709622509781) (lf 123709622509781)) (lf 3440927)) (node (node (lf 31337759285257) (lf 7896071238244798824472) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559213) (lf 116561118134336) (lf 12953559213) (lf 12953559213)) (lf 193520556802136) (lf 3440987))) (node (node (node (lf 1543626759) (lf 954870334661230632) (lf 1543626759) (lf 1543626759)) (node (lf 8486322024707362447522) (lf 8265096193911231774748) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15638012103) (lf 127552879132686) (lf 15638012103) (lf 15638012103)) (lf 16980484269)) (node (node (lf 6346382602072256233604) (lf 7822104113566684741648) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142328850567594819598) (lf 11274928168) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311307415701) (lf 118759604551736) (lf 119311307415701) (lf 119311307415701)) (lf 1139544861982818492)) (node (node (lf 117108525703317) (lf 6198808653873847435288) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651826838) (lf 123156980039726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 9076843038133824847960) (lf 778315) (lf 778315)) (lf 3359023)) (node (node (lf 119309428007061) (lf 123155503644696) (lf 119309428007061) (lf 119309428007061)) (node (lf 516151) (lf 16912449614) (lf 516151) (lf 516151)) (lf 1925283) (lf 3309929))) (node (node (node (lf 40134926016521) (lf 98961281540148) (lf 40134926016521) (lf 40134926016521)) (node (lf 92919941079177) (lf 7895981169550786134046) (lf 92919941079177) (lf 92919941079177)) (node (lf 1941707) (lf 7969732111551181389844) (lf 1941707) (lf 1941707)) (lf 202317522370664)) (node (node (lf 87420906365063) (lf 6420178585559972954128) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308936883) (lf 7822230229749414133804) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 91270471270436) (lf 65426780905495) (lf 65426780905495)) (lf 3227907)) (node (node (lf 30238650343447) (lf 6346436649659320827928) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719513) (lf 12080234548) (lf 106115288719513) (lf 106115288719513)) (lf 8389369885) (lf 3350935)) (node (node (lf 120958896808084) (lf 7084306414808068325404) (lf 120958896808084) (lf 120958896808084)) (node (lf 175926223011896) (lf 1114120) (lf 175926223011896) (lf 175926223011896)) (lf 16443613413) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 954870333050617872) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 95667980976156) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 8560172030501967134728) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959)) (node (node (lf 5033287691) (lf 1135017070347386952) (lf 5033287691) (lf 5033287691)) (node (lf 11745452171) (lf 109961766567966) (lf 11745452171) (lf 11745452171)) (node (lf 1843401) (lf 135249997512726) (lf 1843401) (lf 1843401)) (lf 13724904574675183108148)) (node (node (lf 79724123619464) (lf 7084333429808762830864) (lf 79724123619464) (lf 79724123619464)) (node (lf 103916265447573) (lf 11543363628) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603593) (lf 118759604551736) (lf 48934106603593) (lf 48934106603593)) (lf 3522833)) (node (node (lf 118209782145159) (lf 8264952076524132401176) (lf 118209782145159) (lf 118209782145159)) (node (lf 104466222563498) (lf 8265105215404137693238) (lf 104466222563498) (lf 104466222563498)) (lf 6375989279) (lf 3277139))) (node (node (node (lf 10000343173) (lf 900827138327379996) (lf 10000343173) (lf 10000343173)) (node (lf 30239724216359) (lf 864776895597117468) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 82472901722126) (lf 40136939708425) (lf 40136939708425)) (lf 1941613)) (node (node (lf 10537246859) (lf 15033983072) (lf 10537246859) (lf 10537246859)) (node (lf 846771849111306380) (lf 95668786282536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610133) (lf 130853024677926) (lf 64327403610133) (lf 64327403610133)) (lf 13798700558169410289718)) (node (node (lf 29139004465157) (lf 7822284257551779889168) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 864786791201767470) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441666201) (lf 129756868477016) (lf 119311441666201) (lf 119311441666201)) (lf 3178789)) (node (node (lf 10330428896601853558792) (lf 109961363914776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685058205) (lf 123158187999296) (lf 12685058205) (lf 12685058205)) (lf 106994141370981130044981282) (lf 3375457))) (node (node (node (lf 10134560903) (lf 878300894926897196) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 9298122869240100470812) (lf 1384489) (lf 1384489)) (node (lf 13490495625) (lf 8781623034677966864398) (lf 13490495625) (lf 13490495625)) (lf 909391)) (node (node (lf 43431850270727) (lf 6198808649475800924176) (lf 43431850270727) (lf 43431850270727)) (node (lf 131403384938639) (lf 9298113868637915480104) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 127556503011396) (lf 134704470204565) (lf 134704470204565)) (lf 1720439936224313406)) (node (node (lf 99516339626117) (lf 7084252369413516525592) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772813353) (lf 7822239241346715402292) (lf 31339772813353) (lf 31339772813353)) (lf 1810643) (lf 3277107)) (node (node (lf 972878684850667668) (lf 6641539521041959993372) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575607) (lf 138552693194836) (lf 12953575607) (lf 12953575607)) (lf 8929278100447367282850) (lf 3457393))) (node (node (node (lf 92919001325703) (lf 1135006073083625524) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168319113) (lf 7084333437505344225310) (lf 101716168319113) (lf 101716168319113)) (node (lf 1941701) (lf 7305739396888977145876) (lf 1941701) (lf 1941701)) (lf 1990771)) (node (node (lf 96217938911367) (lf 7822131135164449013776) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 7084369473998944649260) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038389123694614) (lf 127554355527716) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3326211)) (node (node (lf 47832447049751) (lf 92369177608216) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973658265) (lf 116560312827956) (lf 101716973658265) (lf 101716973658265)) (lf 15101304989) (lf 3506497)) (node (node (lf 1288081172555022350) (lf 92369446043676) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1597507) (lf 118756383326216) (lf 1597507) (lf 1597507)) (lf 16443547813) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 1135014318145765392) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 810733700068573212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 82472767504396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108608430249)) (node (node (lf 11476787339) (lf 639043) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 1008893184392675358) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 91270471270436) (lf 1728595) (lf 1728595)) (lf 139104664461525)) (node (node (lf 12013707411) (lf 95667175669776) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 8265105209906579554348) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106505241) (lf 118760409858116) (lf 48934106505241) (lf 48934106505241)) (lf 3490073)) (node (node (lf 7896026205551489900678) (lf 7822239225953552613400) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389140541) (lf 900825483825446976) (lf 8389140541) (lf 8389140541)) (lf 14967038111) (lf 3359063))) (node (node (node (lf 11074117765) (lf 13087506460) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 9298023790048298139676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745221) (lf 118756785979406) (lf 57730333745221) (lf 57730333745221)) (lf 8389500973)) (node (node (lf 9731940485) (lf 5756068777307456864272) (lf 9731940485) (lf 9731940485)) (node (lf 8707709974640019669132) (lf 9297969753449839362088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632852) (lf 1769560) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 135805928259766)) (node (node (lf 86321931657363) (lf 9664315408) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957911) (lf 109962840309806) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008925627905638600) (lf 130857453863016) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3162407)) (node (node (lf 10330573028832560971784) (lf 1134990677303214104) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16980091037) (lf 117661166649416) (lf 16980091037) (lf 16980091037)) (lf 1876163) (lf 3490145))) (node (node (node (lf 11208351879) (lf 11544059948) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 6715371534432717832222) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012041) (lf 107762072190996) (lf 15638012041) (lf 15638012041)) (lf 7449731119)) (node (node (lf 25840603750411) (lf 6715317483540607893520) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071961176664260750) (lf 138549740404776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9002984002601856041108) (lf 129755660517446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16913268928)) (node (node (lf 6641530511650192507012) (lf 8264843990133075312664) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542185) (lf 864790089736650804) (lf 35737953542185) (lf 35737953542185)) (lf 1728715) (lf 3473717)) (node (node (lf 1286173) (lf 711654508266242076) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 76974940848136) (lf 12819292319) (lf 12819292319)) (lf 7315693637) (lf 3309941))) (node (node (node (lf 92919001325701) (lf 12214362166) (lf 92919001325701) (lf 92919001325701)) (node (lf 828755251310133384) (lf 6715425577628246376478) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1941645) (lf 90170020102166) (lf 1941645) (lf 1941645)) (lf 16577896691)) (node (node (lf 783713206245908618) (lf 6641584550441164013584) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64325255864357) (lf 100067101294636) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 9076870031144286797860) (lf 135804116164807) (lf 135804116164807)) (lf 3514795)) (node (node (lf 87421443301511) (lf 774702704026288152) (lf 87421443301511) (lf 87421443301511)) (node (lf 516157) (lf 123157382692916) (lf 516157) (lf 516157)) (lf 2072797) (lf 3195205)) (node (node (lf 122606218043535) (lf 7084324429206577840156) (lf 122606218043535) (lf 122606218043535)) (node (lf 680003) (lf 8560027915313891016712) (lf 680003) (lf 680003)) (lf 7449927751) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p25094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe2c73bc59d040d362e1ee8346843f362c166402b841600ac151821e9ceb19fc6eb4e73823a0592738c09901f91b0e04c80f88d831b042e286c29b6736cc2b04e6b828e39aa12ac2150c2a0952737c3d91c1139b6403876d87121dec3b6433986721d8e40087e70ec539ae2be81ee9cd3129c3444e67813203ea732c21705260082731c331047d39861ec83f49cbf004c2eb441f8c060fec20f4e5d85d60e5a39cc2150c22175a382c6670e091c1e39c87eb0e0d1f3633387cc9cb7004400b80fa9cb30a4416c479d8fce1e7272bc6050c491fbe1e283e68df31fbc37c87b90b51102e1fc840a8f0b1fa43c24e559942330412e8cac9ca7082c10f4e518c0a188a727c2150c22175c00a82528d030c441cb45dd8d021582017c2fd0bba00bc1104e4d8522027c07c4e4b830639262cf82089b2b0f7c6ca4e3f9c7e16a2723c3cd02de07e2722c3d101ce07ea714c3c51c51390e34f86990bad39062d58e3f87d638f63df87c10eed1bb62b285210b4905a62d484b703c9058e0b1800902d1024e10980390bee0c6c13b82308123024c00280908dd71c1c00186ed0dd538ee2d58e398daa38de6bf87b69c6b1eec38ec7e70e3938ce10a834304e6094a718c4d10a8138be227862a89a7131426985609c5b027c16880f89c57010c0b24e29873e0faa3b2ce230ec9389e08e819c8ecf1f443b347df894a158237ac6f50fbd38963da87809c471fac39c4e218c12387a3d4c11f072d1e963e887a88e571e943954429880610a270fc403085538662018e189c3b089401047018e6a16ac38087c29c2338443954e1b8ca60b7a6b7c6fd0e611e4e6b787929c33185c2154e17842a095270ac11d0331384e1dd83ee9c231ff43db4e0f82b2051c0104e0d8286054c0104e0b8b961a9a704c29105bd0fbe2be83ee9c0f15e426d4e059bf216aa217c4030c2e10ba701c2150c2e0952700c4a509c11c363f1870c8f1f1ff43c7471b8fa21c6a6ffc7eb0efd37f630b82528f3f1ff43cf4dfb8e461ee237ec6fd0f251d263f887489bf335ec3dc47a58ffa1fb23d0c7c10f491bee37d87a09bef16046fac3b103e137ce3c087b50e7937c62bf84849bdf0ebc6e1452b8a561dfc3f587a69ab716046ad4ded8eba1f9c3924deb8b060efc0f84de98fa619c26f3c75d0fce1fca3fdc7fb0ffa1d626f2c29105b5378e30386229bc30a443268227057118b62dc86be8c5718ac2dc862c9bbf17142e586609bbb16e42dd86609bb71bfc3fb4dd9814a18dc6e14dd78c1a1afa3e9c7fb0ffa1f4a6eac06b17dd374e6d4863f0fea19c43ebc6fd0fad36a61d38da89ba335fc3f64dcf8b2a195c3684dcd875e0fd26e5c37907e937261ba8d7085c70d441ca82e29b8f03240f84dc5842e08641cb4dc385220af26b2c6571ac9370623585609b7f0e3c16d4dbd877a193c3674dbb80aa023400380fa9b731bf438a810a9b6f1dcc391c7f10e451d1e1da8291044636dc374c47f05710a3e3748747051d36de11183b5056d36d607b82069b670494102475b8fe21d6a6d8c405080e15826d7c4a109e936b61868da49b5704a434584dc855718fc1554da98ade18fc3644da785d6369614883b5072d368e2b781e48e0735ec3b94547875218fc33887d30faa1c0c37c878f0fde1b242a38d749b430edc0a681ee9b3f07c40f683b702c9367611b8cac9b370dc40ed4d998ade1b1a6cbc15503b936560c082048e7f17a431146698bea105a333c7e90e7d170e33385c30cd1364e06d8d828203310c07fc0ff001e04026c8c8071b1f0f9c3bcc7010ef11f1637487c50b6d362e6b486d49adf1f644014d6990061d4e3ec87528e9f1ff43a74d5f823a00826aec4971abe126c49d8bbb0b62362c24b8bbb0b2a35726b3c4a509b9357624b8bbb0936357c6c18a971ad216c46b78d5d1acd363633886c90faa35ee3f887ee9acf195c6b386dc9abb2eec49d8d5f1b062a5c103820500ba15cc36c8bc30cae35746bd8b3f01fa0f4c04c809f0daa35dc31b863f161e0ebc15e4d7b8cae363436a8d7b079e2b2c5c4806b030226da6c6c7fb1aee1c0c31b863f0e422c3c6ad8291075e290c15e80a503cd35be5dd893b1ade362e06880db152e35a41034d6f9ade360c54b4d8983f6361e3b88d858ffa1caa6c1c5970cae0f5436a8d8183f635f640287338f821cca6b7c93b1ad2081c102805d1ade2e8c36c8bc30cae16546be8b3f07a6043436a87111aff1ff43fd4d7d8b2a195c49d8d7d021a1c4438187fb0daa0f3c5c4818101222fba6bec5950cae35ec3fd8d770e0618dc31f8711161e042414883af014a0af26bdc6d50da20f3c3578b8906da09046bcc3f5071a0d226bbc7fb10061c0c37e87ed0f261b246bac54b092535ce1b98d71875a0fd26b7c10d0e2a1bf43ba8d6d87920faa6b5c3b5057135a61ed83e1167e1b7432d8d678db22e8c6b2c3c90b2a1b546b1c3eb1ac31fec3fe87709abf15cc6b08b0f1ab6290c1d5839d1abd35861d4839b1abf2f0c36c8ba29abb15cc2b78a431ab62c3c31f83a90a96151c33887d30faa1c0c37c878f0ff61d2424981070daa0e141554d5b819a0eec0f84d598b1216345504727873a0fac054877703ce1bfe37f87269aaf02a40f3810b0e461fc43894d558b1216aa1f7c14f03dd0fb61f7837f07d9354e2b4839d03c916be2c683c703f116b62d785470b59) (q (ReplayFast.packedGroup 6 0x12a40934f2784b6341a792c6570da93c8e2f982309e43088c79086cb05713c8611183229e3f129428540c1818237aa78ec68b06493c6e0aa83249e33017c0104f178cb237a278ac0c5057937a66f486d49adf35bc2494f138b3a3652780c6b505ce3c0277cc3e11df13c461ea8d810da517762ee86aa9e1f197c36a4f0d82620792785cde7060d3c2636a879309253c1e09481e49e0b0fd41c982b89e07056c0f74f019cda1b5a77fc3d905bd130626085609dfb15dc3f84efb8d6a1b4a0f4c13b03d13be60798e769def03cc16f47a18f42201277ac61308553bce2fb822c9de303040f84eef87ae0da46b8422b808208aa776c16b0d5e0d2a775c24105b13ba61b6862a9dcf15dc6fa4ee58aee07c2771c0650851357e38a87308f6b00e4117445388a61ed23e7c05d1abd1e3608f82f6881b12e420647098dfa1e3230ec759060d17ee38487cf0bf6187276cc3b107e917e62fc8ed884f3010413c4ee18b3e081a76fc68305ed3b7602085f7063e08c276dc3d71b91172e01380728b77172c2dd86aa9db3011420b44d78086135a13cc2790bda3b5e18c82309c4301947104ecf8c123b3a76ac5e5081518d623486348ecb1d941b34ed384ae18aa768c45b0c553b3e227832a9d9b185c128470b8dce1c2c0564ecb865e2b12764c03105fa082a3cbc79d0f2d3b1e2fb82309d8b05546b34ec382fa049a047c057038e023a760c3d91ae53afe2fc82309d7b0ebc1fa839305793aee01d845701193ae602b81c701113ade01c822a98bb016c62e4eb5829a0edc2c081ee899b251c4a485151285130e26684c29d270dbc1fa4e918b521dac3dc4e518a3a251a6e3c2f31cd118ce14c85d6853713ac35b409b8c66026c14d4db59bba395a6abc6050bce1892678c5810fe131fe1c781f08a5b14b43bd47fd8292049a206c5e308191bbe1c5835081d31bbc07447f1876207ba3f4c3db04011f9e1ef82008fc71f8c65347c18f8233c2387c58103d91bbe38786ee8fcb167410147e3995213a463f44d789ae19a23ecc05b08511ed602d87b48fa311ac05142e387ba0b8a3e5ca8b06ae2a123a2c5e70c45107e3a2841e8f9302bc01047c79bba39423c3cddf0c191d163c3874504791f0667b826119dd1efe38d8002885b185c21647b58c1210b20b4c56902d11ece1d38d5685570ea415547b188023a4a110c5811b8d082e1058220881f0fe4207423d841a08f23d7c3e11b6910861fd84208ef710fc74847358ef61cd2394c77b0e511c5e3bd87168f2b1f043df476f8f821e5238fc7c10e3d1bde3b786f68de31ed437846f38f6a1bca3c4c7d90f111c563ec87148ebb1f9c3ae476b8fe21daa1c4c7f107111e2e3fe878a8eaf1f443ab42e98fa20ba23d6c7d10fc9119e3f184668dcf1fa437345b78f9616da3d5c7c90b6d1e663e385b68aa71ecc2a947978f5e154a3c6c7b10aa51e2e3d585528ed71eb42a944a38f32128a3abc7970945119e3c584668de31e3423343898ed60e22174c75705d1000e37880028ddf1bbc00146e78dce000a379c6f300051bde37b8002869f100c1a7432b88060caa741c2131d0500ae2f0802a883f014c20f4e458b2e3912017c267005d3ace1ec8dcc9c5b017c716429b842e0a6a128c21504a1093e10a824e8467084c1194231842608c2116c213045908be109822e849b0854126442d880610b217bc21905ed12be20384ae8457084c1154d9987563662719c0631c65380e0338e029b7b15fc6de4eb1872a0e4c1a447cd894a1422160c179004108fe2fd820d0f9a08fa15dc2bb071e0b02748c0311d213abe0af8017019d3ab63078e1e9b4f0f746d347458ede1d12755c33d072d183630686bc8f9b1f3430e4ea98112001c07e4ea1842a0d1430a824e9b3f16046cf479b8fe21e6a748c3f90bb63a42217c067085d3a06090856089ab1354740440d87f2103204ec09d0ac114160e58ea089ff141427f44c389861582753c57909b910ae201805b085538ee2c58e3a9d4b14844e24ea38bc612e434b4ea1806e023a3b4c7fd0ed20e22224c60908913a7e33f86bc98bb100c30484530855138e10a8c5c89bf137c2ab84e2882f100420b4e638afa07b23f5c5e90f4f181c31247818abe15742844629872a0b6218bc4590c510c3e18b830f072d1dfe1068e628a5b1dfc25a87eb0f4e14b219fc33f072d11262f5844889ff13fc2b04253842a094a37ac6f50f0118a62f586289cc7180473144498892188a713c1c31c4d3a76391872c9d3708343008337047d3a662f486aa9c67182c71944f989f613e42b045118cae24fa287c50f0ab6144270cc0671c313a5e2998e95894a1432749c67f0bea175a748c4b5081919a620086688e131ed4384434f8c26016c216434d869a0e441a7402f841600ba387c7e30e1d3a3e00480050331109e201842686570184215432786560e341934e8d8b160f543698dfd9afa07e262ec0671bf906d60c1859f0a1906c622a85eb0c45067e0cf8c5d0362333a0cfc1af036a318a0cdc19f0022066a5fccbf91d1a32ac1328cd09d1b09a41358ca297f32fe45f8826717d53a2e109803f04553a261e3858d1c7d3a1e08e815e8d5b1a5452846a98d5a16f43544d9f802e02dc6cf474d8fb21d32742c28d05993a0e2fc82329d03131c2b045478cae151a73fc099019d39f633f86a69cf719fc2fa86a69cf3) (ReplayFast.packedGroup 6 0x41b680c80db20a541ae1dc8f209fe32f543918ff0a0d302a461150678d46405a832cd6517993c3e2ca8f0ea0c72ad406c8a62a0c3015402e81d483930724102505f878e406282ece190a1d416e0c384250a1d3bb679b8eed03f141662ab855f090940ce10c90329c373d7470d8fd48ac7158c6d05057852a0e5a814c59920510b060bf82c0a0ab015404650539b721cc2828c1791e51413e0ee81d700ae0232826c0ff1871412e1e881faa08f15bc1d5904703c9412629b81daa06f03dc81b4151845205441934c47988e3d8c680500f81b20f4480750479bb63662822c23715b9410e1038099204541065ec851917a940fe3bc8e2882af05140ab8020a07b361c1f5503b83260812318c631057140e61ca838f0c6540de07a80208deb08146d9819c8d130bbc34440318dea00c281ac323064a0104117503385da00827a5ce4507a23d2a818cea3065140be0a280208c6737143198396a05b2e3406d8a889be736745a7401b9be6175c00d80fca0570bbc1cb502981b207ea802d005065140561da9014953f2a7c5a280db14f5409e56e902580d6273a54fc0d901ba2a7a811c205040e017407e5021802e067280fc58108fe07c280ec23717de32b480dc059049936b614883b51b5a0ada80cc0db0b2e07ea80bc4110a76137a80ac2b920270c341cb501182b607ca15fc30d057d3fe62be8ff88c6b0a5431a500f8b2607ea781c3b71e0540360bb859303f1402e2b78f88a01336a42b78ddb1f11401e1b283eca00b0e5415f5003829a0edc0f94ff7876e07ba7edc29105713c5e1e98f169f3316247cc452d887e14b26cfc0071b3d3cc61e98f309b5f161c6d742e180ee0b827d3c5951f4d3f0e2c98fc29e2316647884f0d87463c323abc3ff0ead128e1ff84a285d30844174428f841e0a3a233c3fd08cd1bc61fe86f09e6f16647fb4efb879e3bea778c3ab1fb53b560198ed4881b15ac79b4031806210321ddc3bb1de13c0e2be8f02a0030f6c73b4edf87620fba15ac5f305690c4e1898ede885b019c2164e83808a3a0a7fdc3d51b0a35fc7fd4fff9e6638dc6aa4ffd87b63ea27fdc5991fee07e4357816b0a193cae2c58f2a9ff307bc0f880991c1d3fde1ea86d29e3b0eac2b787231af6079478e8d989feb15ac09983ab03c93fce1dc81550d460c926c5c2411b153bee2c88efa9f1f16047c74ff18ada3e227f7c58b0b513fb63db85a89fd7161c2b485a89fd307ec6af810c9fcf0edc1f747bf812a00a43df4fe58b2605c40fc4fe38b1a16ac71d87b70ca6361473780d103f53f862d48fdf9c6e1b4a6d7c5151b5d3bae1ee8eea9fbb06041ef83469e330b6c16f80991e313f6e2b781e6890316040f842b5807e0ad4119447388e612042b04edf823e3b7a72fc057023a07040ce4e5382e205cc545423f865e08fa301c5e50c05107e029841e8c0700cc30147458c121d126f9c0151cbd180e2058df31ca5107e301841e9d9317947644fd79fae231c09988dc9faf04ec09a88be9c0b38143644ea3807e3f5a37ac6f51d453f660c481d69faf17cc15a822e90ab02a442a4fd58b3207ea7e9c56f07561b227e8cd8707d13b360338ecc87cb1dcc1f24fcf8e9a1dd23dfc7bf02793f3622f862a84e7182c1394e0b9c161942139c2730c493f2e24c86229f93040c08b4fc78082059a39cc6310e713f16200840308c506c630281b0870716341c14fc382e207da7e0c52112753efe2be80a10ac13ef62b48f0c9f7737ac01e8f72832706340c980209f73162c2b4876a9f6f1a6c35085d69f6b01ac0874fa7851a03747d34fb387be167c0ca82049f6317142dc86aa9f5f15a47c44fad87be06041004fab8b3e060c10147a38dfa1e8a7d4c59f030608127d3c3d30cbe087a7d2c3df032208027d1c5691f123e866fd85a89f3f16247cec5691f123e6e6fd85aa9f33036c7cbc1fb1f2b38442d64f938b5a042c38bc7170f853e46037810e9f1f17d426b84171f1b03240f94f8b8abe1574286438383f60ab670885a885530ab41c182a89f130e9c05481e6848b09141a64f878942146425f4f4f87aa3d3a7b9c5831ee53e162fb82329eef160c7bb42e186e2091413f42dd85c20e4c16e4f83829e398a7acc3b71eb13e06120834c83fb03440fe4f7f87ba09047beceb105b53dee0c381da9ef315dc6d04f77829a3dca7bac0c31bd53dce1df81ee9ee335843694f6f818607b27b6c3d905b53dae30a824e9ed312b40934f6787b2372a7b2c3b11d2535de2cc83d501b635da7b1c05f04993d86146823705913cfe79f87f29ebf19647aec3d50b321b527adc36f1cc135de32b8d771e493d660a681ea9eaf17cc1174f1d82523c727aac3d91b913d4e0738c529ea3090c123837c8243048434284ae9e9f35f40fe4e1b81a2386a7a5cf4b05991d2e1d082e706ae0874181874b05593d362f9822c9e971ccc3aa4f49845a3d1e2fb85f30d9d3d160618df69e8735fc79245dd88e217727a0c3bf07dd1d2e3ae874a9e171a547854de98cae16546f44f3f8f3a12fa79ec2471b151bce37985b69e770f243694f3986be1fba792c5951e493a4e1eb8e929e6f0e9434a86c69e6b1e8427a40bd86da0fd2058c0bd01613cce2cb83d51e490f9e1af83e69e63196436a40b1816200822f8c5f1082d3cbe1f38f2d8e061b22795c6571bd11d8e3b186d29e170e9478586c69e53))) (q (q (ReplayFast.packedGroup 6 0x35fc77683951c350b3e1488dd90ffe1cb470d42cb859e0e141654da38bda0aea180c7231af6368c1808d98a05f0e8c2b6813b03c940b62b7813b1e15409e1e183e89bb30eac2b787231af6376270dc3d51c35403601b815e9fe30f348064dd99de237643644f43879e3c9275fc72303c93a8e0228ebe86071c943ae830297c717a43534ac385161da2544c009002202224f1c2bd057226ee01f8ec681f303e44b4ceef0dc51b0e203840109b103e6371902d01f23dcc2c183b913761b0a07cc96901f240ba4b4c6e312d2041407c86c306e62b0c81346c39e8640b41dc86c307c20fd24b4cf43205a1b0c1f083b901f23ea41ba8f6713c625a2531cb9b14631ad45ec4969964625a452c49e38d46055475190aa92d32e6c4b48ff10ffd25a677d8bd88d871b8c361902d01f225a46f590a906e6308c59189e3146202a456e908112bd25a681683b9215225a42c18f7313770c7480f86ce92d303e48548373014a1b0c0828ac312d22fba361c0f9205a3ddc5448aa717c61b0a4d1c3c91e490a9e1cd82a692d3268c4dd906312d201ac5314ea39d460c9a859c2df05b6017c73350b18b320f540fc50ab87721a8c2bd86ce9fab0f547ea502d8dca42ac7a1902d020a0eb41ba837321624264813d02717dd42661f09098a16342ac1b9837501f2041456e89cf00d62fbc561902ea15f15e4242855f09c135c61f08d70a133426407b8057040142b67278039064140b681686e2a0d33bb4390502d9dde1b94855837306ea0eb407c8105164642b44d18bef1462426402a902d187128c64d18bef020a28c45619068a15b0dd41b98aa715ba273c840c10502de01ac640908117dd42ae36f90a99e86421e1d68e609377421c4dd50a7852e02dc3e850a581a23922361d0631799165e2cb80db0d85428e32980d105b9428629884a5213f1044703509d9b221b5284ac217042a0b6a6c0cf5d07aa16646c04e4f8642393c1175091894a14c4847c57908221362831c0db20a6418a844cd7f2112194c7ae5089879a36146bf8fd5066a03443b4828b05bd41e60c8818b004141de81a806305b1418e1e69018866b0f3c2cc8f37066a07e281ac2df05b21844129502f97c6308a3efc5790fbd409600280fc97c72c8c0548a5895872f8c01a800f019d268e4d1806b15853fde3918f889fd3120c2704f8787360faa7a5c71d0375367e78183b70b023ad41108d9f205e3fda7a1c0f9169e2c8c7d38bcc9ddb16641ea8d851afe3bb2727c3210bee0c9264fc28d1c9d314619185f320691cbe397871d036d311662882a3188929ee2bf86ce8de7327c53d423b846a0d2211cc23b04721bca793c05501111c0e38183ea859b0f4c32c82cc9e430f6c10341b98e4a1c740dc4f0980d206e275cc59f032a0822727c65b1e9537f630a86be8dd71bfc40240738dd601ca6eac3db1b91341e1338d0684a309441a549e394e202a44f14dad82d606ea6c1cdb707d10c362b6830c971b160c7b9831d0d9d03e607c86e2953f2a7c67b8f2718112a7e7a1826304d233ba4c5c5951e111b0e1e68fe88c8b15b41ce830d82660792127c05500b20b62114c1851e7903e61da86db01f20dcc1fa8373076a0e441c98f2081f32b7436d824f01f20f6414890150c8a192c1b48da5061a0bbc1148e571c9e3952114c24f01f20f641488dad06ea041416d8e6f00be2f8c5c640f995ba093c1b483751bfa262c1278dfd06d20dd436d83b50d8608a407c86cb061a00dc83b8d8293173d8c126806304022a7a114c24f1bfa0da41ba86c301f208a401a82ba8d872fbc6ea806b131503e61278375020a3ae484a80f8861b0ed418686c29e872ff412e8c009c9b04cc7c34dfd87e2093e759824e9be7171c2e686609b070ed41149090849f0ed4847824e993f364c5a2426b801e0932127c24f1dde327a127cadd065a360c11a824f1ec6406c305826a9b3b0eac6d14d839be62b726abc3d50b3237f47ae4b8da04a2fba544ca89171a40b46c14c4f879e3d0a61bc3d521112cc61758346953f2e6c4e78a9f154e05bc61b46c385620e5a07cc0f906d20dcc1ba86c31662428402a8c3920c603646ce8a888d87015c02e909e81f30ed41b4837306ea041407c8c4f0d860adc15d8e4d1aae2cc6598898b20f229ea6abc2c51872355c72a90628d8704143618be3213a2ad4598898b14f601ac0b78be6989f0dd41b9836901f204141148089189e42866ea8975158641e453140f9820a3a3c0cc8089002e03e484fcc4f213b37548318c389bab36746ea89a2a137081402e8206a13302245f1803703d539c63f68d7f1df50b166568c39058a3312627cab51baa262a623ce7104012f8e01a808884d72a7c5f18c4704d6313a128c61500be094264fcc9f1661425e7478057011133962c983d51df605dc6fe4c9f95122fae1e8908a84bf2fac132825f193d2fae5f6825917d519b66728ce70cda338a84ac2011d530154754509380ae0672848c035056d422614882d91bca034432990891fa9423e1ed83f4a11b016412944218cb61082845c659205242266be8f5ca10f01ac566508585ca0ca2841c5911e6142067478eb8a02315f4808507f8b32391a83ec00504993dae7b58e03049a018c287507b87860d6c1f4507982de320283bc395065141d61cf86c6a0e71abc79b4a07873a0e6c50350718b863312837c36b1fb1) (ReplayFast.packedGroup 6 0x13ac6704c8989d2139c64447dd87ea0ecc36d47db95ba186c5e0470d8b461b6a205c0ad1d4d00b6016840a890f121c3c543458c2a0d1435f40ad80823b5a000c7db0fba1f143868001015937ce6f987389e9f16647a745cb8886172a8c1c5b90d79460624b85f8a2ff0164138808c9e9704cc7a5830ca2fb196471d517b878e16347204c9f81ce327a8bcc3a90c7e38128bbc58d0ace44528bac3af1bb13dc63b9877702d31c8c6bd879502d23662657c59d07b608124ddc31b1375328e6518caf04b62fc26b6c3c90b223dc46b651738af212128b8c58d0b5638dc79b516f8b363c7a7efc3cf0b163f7a8b6c57909b145ae06282baa0770f6c81d500582de0f341564d678ae214bc6b34223876a088c80242bf876a0e5415f4df98ade16946fc8d98a2d336748b3ce9d03f142fe17390be9e370bac1b58f1aa2cb0ebc7495163873e18fc7968f86a2c315a4473515f9c7a16b28aec609084d456e71b85aca2b3192434f86ce9adf039c6b74e6d851a39b47984f3f881a1a5479f515787460792854c3d31fc1307660e8443087a34726bcc36d1af1419e0aa906696170e74585509586e242a2828c14320a13c3e1e98f0e84e717a41394fbd87463ef27f1c3d51fc53c6684a8f189e030f3c7804e058ace38128aac3cf165538e62c58e390b51454e4c1851d16413a962938ea4a2a30ea43634e69874e079a6a9c6eb1aa52c2e1d38b0a82830504734511181b244428a7c3c71fc9412e06c904a974314545d0514d85d60682809d0130b55452e3dc85aaa293160c7b9831f2285307669084371a5930566a18c1498330e747204c15982a306460e51479812300c21a8c048ab3157c2ac84dca28b0e9c0f2514387721b3a7efcfdf0b550c8e1c8838b064545062c583c91c8144e61099138a023160c3674e4f879238ea585c3ab16150bb600482ed0292393a761c3b7202124ee761893aa27f33041348ca08ffb12a43fe513d80da06f289dcbef1982098c656469d85de1a720abc15703dd351e1ce81e69a87350c6a384371a9144e610b82b8983310d460c4d43887a110c6a14d6d873e35b2734c4ad1cd144de2f58416971b0ee45c64bb18ace15945d8433b879e0cea3b1c6b517690cee3b1833aa26b361c7c349af935e26b428e8baa935f148c28a89ae97a744d44e3851d17a544d62918515139944ce5518515154944c62b4856513e13ede1dc8fb70d9d3f862c58fe0a25f1e842794d0599ea341412d8c06a25305ac156510d842644a2761c52711a102fe05f80208ffb0bb43fe4e6985da3b0a34ec69d1cd13946886851d0a4e2efa265ce5111a1130626584c0a25b159c2b4856514a544ae39181e6a253085413f5127806e0ca2892c05b00720232809ce1103f10ab62c682ad03f136261e38d88862b0c54809423f80a208fa891d021139614544e2510f872a0e3c19445c5a21e2ed2257c5c5095d448629185271779447e0c185370a152cc602e805f1661447612c8ca0a237168c26650758b8a16e43524703873e1c0c83a511992d6148c55151178186120288ac5ab1c2207ea889c9b30a462eba888c3d10705443e28a8baea21b272c28d89b6a2171e542d650218a3a148c5e8400f801e4082884c011000a059a883c5d10b7e1aaa882c6591ec10b2614682c898d70874635430382760c0c81747518cb2166417383cf21c60a343ff872d0ea21b5c0fc83370591440e6e886c8a1c31a2c870510185ce438a115c185048e0d320f5ce8b045607aa19ec397067a0b6287fc3ef0d5543f61b6837305ed43ee6118bef020e30e2812c007204943e60e38204a1ef001c00280faa1272a2484950f580720222879c2f7072d43c61e3906c83d30e8c2b681e883db3c945e6414b8b02052c0f650a982f642a2155c749055535a66b482ca867305dc19c50ef830e01540ed503b8b3e40ea167c3af07b20b3a876c3d321162a9a814c3d32051293e0988a4ea1d7167c74a506387ba418a779cef31e9a3a2c741822b215d1cbe1e7859902de1cbc0fc50e9843a3282873c22d194107b606481eca1bf1cb409490dea1cb129470350e3851a0e841c450e182520c1a86fc75b060d42f61ac83068e6316842b042c781a242f211dc72d0e620e243a982e504760b1a86bc26d056d089611290d6a1bb0ef41cb50d98af2436424245f58bea1aaa00bc017002203f286dc415008d4366208849c8d071a0c3534ded9bda3c3286bc0cb056d1a1e34384ad05ed43561de864f13c636f21a4c2f30691434e12083dd186d0c161738304a1a309041ee8de4a13b0f2484e50cf9f521b02866c3e10b92173c3309094a1970e746b242f585ea0e5a864c5c90b9e198270dcd851afe386a863c6530da102f61eb80bc86131a2c1844a4f826a293a862d02f1bb610326c7c3011b1d430e10982150501430611280cb05752d1632c86571689372e1ed8dcaa17f05cc19c434b85e20d2a85ec16b0d5e194c17150bb87b202f233fc67f0d7d42e61c6834a9d730f7c75c50b78cfe3ec435f4f7d87ba09041b690b70e66201479b8f5d0d5e194c7be50b786da0f542cc8fd503f203440b590b59dd60e546c54f4b9e961c92757c03d1d5d0c061d58300a1530bc46c54d7984820f6c6bc42fb870e0bec1524339879e1ad419c8efa9fbb04ac09b86f69c1717bc70542519f5a06041288fdca103091c16c50639b0a)) (q (ReplayFast.packedGroup 6 0x22da006c5a3001917461ce90468983168c371400d801a1b8a202c0d1058910061ea8fe50a3a3e52006c00d1ab6461c45b858b080a1004260883f0afe193c2b484850b56228405287b90cae1c8c71d837f03cd17362b484068b7f01ac08644d18b163cc2203c3d322f9100e1ec8de480370ebc7b3401582de1752006c00d107e461c45b801b001a005420384030ad216fc3dc87231f7a1344408880f074e079418681291a86205a268d187116e006c0068015080e15a42df87b90e461edc6bf84031f123ef442b856909a2216c42e8f251a860dfc7834407904620844058f9f104d100e00684c0802b00548c388b70036003420184c10ad216fc3db87b91afe1c8c20388231f7a215c6a1812910b607942e3c37f1e49101e8c388b7080615a400a800d098216fc3dc87230af6100420383a71cd20794052812909c21b2c41945bfa30e173445b4403801a20fa00ad1870036126420180151bf22242201d187003637e44124015a30e22dc00688391d56006c24c80150b4e1ee43918df908051346186837f074e3c9442d4403906e21641fbc3a70619005628983f7231900361d891910b06100c367800d220e461c00a83d706d21f7200ad1910b06100c1d886cf1e8a30bc8c3801b002a218441644038cf6464200ac8b7002a144c2d687b71b0a228440e8031108d007e1ea8fe4802b171c2e886bf003d003600a801b1e8a00344268089076215f40f781291bea11fc781888508061b3c26883f71f8a2052201c885002a006c00680890b7e08cc6d88585230e22dc4298015001a02242c288b7080610041a9849d0d86118c28988310b5a1eec38e81bf109601ac32a881e8d8716fc2e886a708b61b0a426c3b10afa07bc6fa847f1b62461c42686da9063208c8bc8830909b1b3c268888e902b213440a488f8036461c416888187ae0db43ee482d916e171c2e886bf003e167c416888119d1007e201801f002a066428785a090c30ec42cf8e3103dd2136082918709391f067fb87b884bb1f0412e82591a0d006e00d9187109a22dc41f881d0b1615a42d587b90e463ebc430485397f2212e425917910a521368c88edf076237ac2c18f7708fe441c367425387a639b200dd19100360de404185c70b7e00541d98f671d26385c7e582868037461c45b8f450036162c12988050f2a16ac2b4883e84a73d0c450401b8b8e005400d83b31d26094c2df8625001a08bc72a884c803712648c388b700360fdc42c8897111e45e200dd187116e144c00d8859112e223c2b386278df2433a00dc5bf0b8e189c7a2801b0c36330285cc1d1038e143a458d0b91d25207e40788b1103d46468c386daa31f0f4c32f80dd131522c62b383a90d931be4364488191021ad4458425d9a02097468c518d9122148c412518b81e63ae28c4c36f1d6545ee1e78e3aa2e70ebc6e544b981e612e2881d1031eb944ae1e38f86906710142009172803720cc00d8852a23f0f141f55013a2561ee27eec3d51c713dbe82981fa9e0b0f1c1ce83ea9dc30e7c71f4e59873a3d2a71bc569073a45ea41cc5690aca20e26fcc4310a8a0fda6edce3d07d136de29185a71bf60c32416c82d0a3a22c26d3c3bf03e535162c08f6e9a87100420386a30af61382679c59f223d328e04281dc992715ec26d4c2f8b0636c260dcdb703c9305e1e98e3884bf097c65148bd8f7235ec20648ab8b163cea44cce370b49225606d8c42910b171c2df86248983130445e487b992634aa438c59b0a1521ae1ed8ee090cf34bc67982a3185d213e1d78f048f070f6472c43f78f06213c21c83f70862171c2df84010c46335a427c40107ee100c66943f78f0610cc21f840307ee3372404c3e11f511f162aa81ee8f071e0c1fb8ce28f071f1420087828f8b100c66d4783886a3352372cd43087611142208d448d4b10cc21c8c168cf711fc6f54665887e306a32ac81f0c7e203a2f1ccd519b610dc5fb45d58b1a0f3480944c1803620fa25cc3e1040d006e8c3801a883b16c4147c5b30ac1006e00d84011975006e00d83f7051e10d4660428f8036100c1fb8cdd087e336c36285bf080a1744147868b0d4a13042c28df9116d0a3e00d840307ee337421f88b70b5a1ee439184b91de222ac052828e87ef10c42e385bf0c450a3e2028401080e15e42708485025218dc111cddb1b39035e10782110711006e00d88b7092e2252018c0db1fa900b61f08204803715bc2e6801b112a0fdc20087b70f721ef43e1874f0f1e1c8c6bd84b90e2a1f5c6ce8ef11b323f4c09480a5005a1a2c31b877d0f0642bc4048499102e22648048639014e162442e80310d1e19ec4388223109e035c06e865b05960434131867281af21741d58867051e45d46d3876d110a0f0c43d40318bc600c43e28fdd0caa035c20e8494803722542ea8499003517568c388b70ade3bc439187b90b9b3aac2d5401b903a02a48c388b70ade1b142ea85cd0b8e16fc2e884010dca22844308d550f7245d400d886b0cca037432d8c54a30f16c42d98db08f3b1c943ce84bca08f0f241f44eab8b1222826edcddb1fa512e63918d7b1b3a12e46cc4d3d8d1604a4823488f8b12223a649cd3d09de324a1a0c3411d55141602c8504a28f041c0384c1d983a451a8c2c6a31e35433e1d4863f0ace1b2276bcf13219d177e01d8668805b177c0164ce18c362992644cc891906) (ReplayFast.packedGroup 6 0x1a9242ac359217d1f3629787cc9087167c6b7483598422b42413c571104d20a61dc91848a0b09c428246478afe45620fbc59903ed18d61c988968473191c31a420d841a08e237ad09b0de90cf61ee833c903316447804157876e055a1c0c3cb22090bee1c082fa8cc7149c2d645fb9b262b3a2e9cedd0575173e6ed85a8842f17ec3db4213877a193c78a401d84260e2c10b800b003a0adc23f91388017002c36e45c185ce0ce2005c00b0b82172624d86e28b830ecc00e864f227103ee79f801c8017206407d800b0dc508562c58f9a81f703ec00e83d91e7d03ee78c80fb10b500662c58f16802715a460c400b8032002c61080130b820f7441483ed0ee235fc10a45c18032004c0058c210b820f7c2e488290b9e198c1e083ed0ee235fc43e8f2510c917060058c2101f70f04421908b10d1004e00583bf0aea004c367863718420f046f4889c80331b6444440138b82174c7bc90fe8017002c86480130032041407d889d10863b1444a421593462272005c00b020a432410b80130426006486680fd1cf20adc10a8cc518460b1442a88348017041400580191e5a033a43ec2c3020a004c00c80fd042a0b1243dc31701b2414a41ac659106921d60e381d10a1920a6414835b10f9217e1f186dc880b1a2c202485182523afa420ceab184e20ee73d8c228cd716347234651873a360c32245cb9faa428c7ae44058252359a1aecd7f0667162c36a42ff81520782132c523152908662c485a68333160c6d3401d85fe0f5c328840507b20f6c009801d04320dcc1ba8199042a21444218869105208dc0b78c8a8433174c17f83d70b921afc328840507b20f6c1c582150432084c190826510a24434199832f86ba0cbc2e58c8c865f0cdc1978d0086bb346c1978c968667004c00e81c10331099610a821310d208dc6778d0d1a020ccc1ae8265191620a40e08c008ca30bfc1eb887c880b0bfc20283db1085101617f840507b221a2202c40505fe0f5c43e82ff0782194443a440585fe0f042cc872d03f60f642e785c9042a19ac202465185ce438c42f43178b1a412a17fc85b0ca222e417f885f1b8a0eb41d88317108220a431f883a862f22e417f8dc507620eb4420885f0ca217242e082150ba6084c0e883790d4e21ec42888a709be0c5c72a487b8b82174c353800b042600646188115019d21de644887a9083002c00e81cb02bd0bfe42f83f51cee0bfa41dc8771f1a210217fc651075a0ec442885d321862f8c41d88750016084c00c8cfb1dee033c618881901520bfa67dc00b003a057c7c68828986330c41518cfa985330ac5ef825b18513e360988c5a9173085c10c839707e63e34109821504bd229e45c88a710e93e361f9910d10a119466e286510b92095c2e08213042a189472a48a78d2a229a328c85107e6173c861865119853cfe10b8219075e0e5a796c64f077a44e278cc3db10b70ecc6e245e390b6178a77bc08322193b8606d810a984b05ac85843e587120f92610c3bf1b890bfe61082ff18491d9617e802f03661d9273bce7719713b1632b889c9b1336241f64eab998639ee1518ca09cef0854109911d195939b63518ec49ccb0dfc80942df85be37cc16c4e43a2ea1ee271ec64f0db5304e3528c129c3b3f440fc4e1184de4232707c56b0ed538361e3903d209538261f08e769bf3163c20d84949bcb05c428e82ac9b630f8407982009b0f361c7224dab806238446aa4d9f8e2e0432683c3b10aee3b9468381ee9afb161c54a4d6f895a06342864d438a3a3faa683ccaf001a4002674c39f1e5a0faa617c3bf0b0605647c64bf98b161be62b286f9081917ce14882d91b8617cc15b4bb3873a306c2e84bad8aa213ca59ec7231af636746d586c68bf7361472245db9ade3912159c3c91fc10ac615882b3072d0cbe199832f1a19172e64b83311915098e0408079004101362ed804d04c617ec2e5400d813200f40064ad3840e0e2c0f84ad18aea16741df81ef1dca3eec73b820501320032025c0610851008e0258023228d2a562b285a88f7f36743df8ef08f9b166c3e647cf82f6061405f400d801a1f3a4d8c00d2075055e0068156935f00347db4973801a40ca4b8c00d20f10b0600682c0916f00346cf48a1801a40da319c00d0c65225e0069038912300347fc488f801a3c620c9c00d032522160068e0c90c3003470740b1801a02c242ec00d1cc91a5e0068e428baf00342eb4021801a0082000c0010d2d216e42d8bf508662fca42dc4410876334a364c5670b161b2242cc4a110af15ac79f48538fda21366bf8f0e90970d5481348478d5239ec26d46518bce194241fd0c5152920e63058275211920de2da85429067386414148318cae19645a1482d8cb2195c59e46bd8c0e1af2413c4a50a5e1362412ce291b0e40a2411c00d057a0ae404c8e1c8553087415440bf801a02cc05f47c9801a02ec3e445f5890617d436748219042208c569851d15a1208e291851915b120864b889750a2a25ca39cc9af104117ce00685f30e7120865d68bb30a3226c240fcf0f1afa39121f3c39907cd20761a983ec8f3f03cc7d644878b2212842b285a50f6e35fc3cf86d1090e13c240bc3c90b16159c77048158c9e42aa408c5691fde38f42e8480f81e60f84704480b87320d841f446c387c23bda33dc58b0cab226479845d58b3e12e2006c00d230e)))) (q (q (ReplayFast.packedGroup 6 0xf2439341eb963e0f6c76c83b11392251c07c8b7b14620db456c909903d6228a518cb970d8228c46644ad187522b426c6c0f71121358e6fb82211cd602dc4b88e5c99e72f247cf8b2098ff402459045598822150c2ac4bfd969a33bc5e44ad38b1616aa54ac56914ad22ee1cf8a94916b35fc79b86af1b0a42c40b5834d048e3bb417880c8916736146bf8e1b0b960a5c7a88020915f448c456c541197d22a66ec87b8819b03346f748a380d608745fe423b87aa40a406c828d1e221abc11d489f871a0942126cf63049a018c3f4488d8cbe1e5a424c3e11c1208140bc88a0908b0f5c1b68ed8907b442c3fb482f8792358c798470b82461c2a3b5c3c90736358c787470b80c60672384c3ab2281154e32b8e4e87ff1c8c1ff44cf87a2039c8bb4425878e44d472243ff813a0eac2b78d9d03ce0464014870a866b0f546c28d7f066a1da215fc1eb194105460a882bf1b490ff628981d6813b369c2c5809d0ad20ffc1fe8fb922950fee18d8d6a813b1c2404e88b487f30294094819880170f6c2cf800b10d508260a580b701920b0478541598b3e064c104409d907a133c04e88a9099e0274446809d18fe133c0ac809d105e109424183f907f63dcc6f58fbb027e154c7d580990042018466945538b161dac3dc8d00884b133c0ac809d105e0efc2c1851307f20fec6f58f77084a154c4228cf3095617d466945538b160f542a9876b02d61ffc839850e884b3dcc09f8deb084a0322417c8ad0a46145441788b3113e0f241ea8848913f376c45148938c0e206c3124483877e39dc7c78483033120ae0c38deb019302dc0648020903717a42f3889c813b056445d84cf02b222bc7a0882b0a4e224c1df851307f20fec7b98deb1cd60274422889f0822334c21288910f9230f406d881a915f22ec457851d1e7d22a641585231151223645785151151222e6a280c30b02052c09f8f008afb0e7c1e4858b0ace39020acc58b0ace0ffc1fe878b10c902762cf84a5028e056404e8fbf032600842128d8c813b167c252857d04062b4c04e81928f2f0a3400e44cf9b4e133c2b383ff0b163712267c4cf115e20f43cb88bb1e3221147a2881b1b26227a437d15b1e651e5e45d87971b4e20f4446888b1f1a3b0c2d687b70f8635fc3bc8f95134621ba7cac3c9101620aa7c6c5ad02521ee43cd88a907f20ffc2b284bc9cef010c26b85f1113922367b9883c8f2f20f473b8da70b1604a441e814f0f2e22a2424c8491ffa22327c0c2fd199d3b0e252857d0d4642ac0ad8fe91d85120e241889c9e7f3d044154f198b3e21ac1ed8deb1ee6002e0058204899f133c41e4f0183e20e2c077820115a605fc78082c081df03bc78c4f2d9f5a1f9c78cc0eb0041133e2678da71176161c78c4f0ba0c2080272ec3e1114208023cbc3f907fe0ff42b28796899f1c2445a84cf1e82161c1ff83fd0b5a1edc3c58c7f8aca22a2267c4cf105521fe3f383df0afa0804103818b0aba1f2463f8e628fcf03bc7d244cf907a3c2c0b88da70b0e397478c88a9108a05cc0b588bb10fe133c3f34f1987fe0ff42b38e90899f0efc7b9889100c2133a78ac68b1b79133e1fc83fb19a6133c66d4f0b9b4e0fec1ff858709e61bec3dd85ac9cc721847314f018aba31fa72ecda70aca16441ff8dc587fa3a4210fc3db043e1fc26d3c8b50e13397436c8da707fe0ff441e88bb113e15bc2ca87091b89369e78085991b4d397672e888a9e03322c4224da7913e369c37e88031e6510166bd87231b3a10146cc45d98b36176277bc88500423b1620a84da9d5713ac79b4e5d9cba227a74dc50b0c260caa73bcf73117538ae1968e2a9cdb1b0466447978f2e12f272ec3c91bb51e762b681330f3a1912715c6c10d6a33226edcf250f2637162ca8da68e6b195c4c5455387fe0ff42a9873503f1369e1fd83fd0cae123a6c6c59f1e3d06fe0358363037d362e1d68e5c9b0f16b438b8fb49b0742ac351903087cb0f24146839b07c935be2368e811c55346e677854b231d1dae1fe83ff0ed5190e32185d68a9b148c20688570fee15343ca82648fa7197c4c546738ce61f4c7ae4d0d8aea1b3a63fc7c918fe028a683cb7f17aa1a545ee477f84b21dfa16dc3d71b163e0412083950d5e431c16d4d019ab216aa67dc1811f5a074c07580ef110933be1e98c978cbe38ea646c2e71e1519e62b385aa853703cc16e400d8cf20a6a005c00b0019098e00582628f9f002c3e74c8b8016341a411c00b10451f2600587c8817f002c05f49b1801626c20abc00b02ad26be00589ae92e3002c4b842c180160b0245bc00b116d228600588a09123002c44841938016064a442c00b1109218600588608163002c05847b180161ec234bc00b0d2d175e00585d68043002c010405180a23a6a44ac0451129322630d8cf6843f155410240fb8732450200ec3d3043d002e005801d01f530c61db9116984f361c71442cd851a0b32610c58b22f12b462b3863f1b192a562c68e0c9173159c6aa45d9894a14bc286422781ce24fa0d6c2271fb506a60d681a917ed111e1e48d911e4908fe30d806f088d03a62ec823e812b013c04a80e88f8b1f1410248a785e23da244ec3bf2021225e1b786c0912b0c6c763440b801200140ce4277812609dc20548898a3a38e243ecfbd1bf6350a434c39d1c7d21963db85aa90b714cc73646a58876) (q (ReplayFast.packedGroup 6 0x2d945dc8695175d29e649f881f123d28c64a1894b0d2a24a24a2c945116722cc4a14945929624a45fc8942916b1ec42314835906a0082459c52311a1223e2b385651289202e1e4880a90f7367c2d6485387920f4c8aa454d826a1532425c5ad0e2e043a41ac85d0fa10d1e17883468f8b0e6442546bd830e1af2063ca791a362a6a05ac0b5018d1efe5e3852313791ebe68d8aa08f57263468d89bc8f330d8429185ce8f1b0e4c84d885c8eff167c1f08207040a063445047318a6e416a397cd1b16dd1c06551869515091af60be80208d07214c20642638a6e00841318f7a8c3b0f3c795450d9dea1432264cef51d290cd611b86591ad21342179c58d0e020c5a0adc0450dd21b640ad8bd8856b1abc6bc415b928e055c34180450dd21b640ad8bd8853f0a4412fceb306da43520adc25f05221ba475983d9008a055c1d9815b0c9e405212fc0450dd21b640ab8bd914aa15a45fe415b8c9e370c0528a550ad22b4c3dc872302a22df20abc6e902ae3d940ad41eb85e61af20adc25f008a1ba40ab81eb128e0ecc2c18da11bea029436c815b1ece3eec15a8f7302522a94590901f19422274661829f0d162df45cc8adb07420b9c19a83570c39097e37481571eca011437481571f763dcc09f85831bea1b640528da103d60ecc4a3815b07b20a441cb888f1bbe1e320adc77f17b1055e02286e90db22f640f586e9008a251c7b985831bea029436c84c902b61e647dd83b3154a02dc0ab89cb07b2029412f88b5115e39ac459425f8e22043c03585fa82af0f642c1815705d60da46c582471e7a3ac40b586af1d19056e0948a310b162a943d585ad04be17ec0ad89cb00d62df45cc83630e5d132637480450db23dcc2c18df503d60ecc4228a31115e11c480f889d09921cc23ccc79917b10596008800502c91eae3db87bd1b0a1c5408789cb1c8e01ac5604799814a1dfe552887b16991df671a81be856b3e1415a889c84bf448c5ec41eb8dd207ac78087aa83d71ba40f58f03008a3eec6ad83b30c8e08cc2c18df5016e1fc44308e6b07b6322c24e847f08f2227471886990f56228472e8fa500ae0194031831308c618cc30f837d04bd07ae02286e90b0637d405b8c8b1ab61fc47dd894703d6059424e847f08f210c48a4877c83d701142c186e91bea1fc41ed8c8b0022047462388af03d51df664585410b0637d405280f902ae2e348918049199e3e4c66a8ca901a23b543f48fa50efa018c3608667196a1dfc664425f84be2b6a1a4c24106e20d22374c6e9176a29541ce8d6517911ba65da89470f321efc6ad86e88f331b8c02286f10f551c2e06d8d8885c7091c17146f187c220d216cc70b05b11ba66338f871641031e06380208d0733cc52a4675873a15a48a0464d8cb63a12158c3010ba106860bc813f0f8905461d181e6808b2f6c3788947008a31fa056c0570341027e01d81dc808b01140a8879907b21b6c04f83af05223d547b380ad019642cc6ee82310dd102b61d78eb31ece0f647aa82911bde0adc32682b11e4602b43418f8d1e7d011604f86db02a21e642b98caf0b3a125c7718045200203d416081790f5e0f6433a85391dee221420a8f8d1aba157c2538dc91c162f8c242803518392a7631b90588ceb1b6c3cc8151013e125c3788caf1dc601141ec8dc91bb61aa46cc8d330fea2c842da8d5d0fae18fc69d84390ce901162ce8497195e400407a82c107b20ebc1488eb322e6032c87c862b056e35740228c1c8f331e6454e89468f331bc43cc88311ba62c823ccc09f0db6054424b8f13200245cc5a686590c563d8c5cc8adb177e08dc30d85c31a1d1bc652a86db02a2027c7bc86f08e07377c87946f19dbe376c37841518db6027c4a38799176a0e7c78881510f7e3c320a8c56f073e16741f08207040a0f2407a82c10e061c9c67483eb0d1618dc3b987231a8e367405281291f1a376c0a88b209f1b14e420a84de9e232ed404f86db0f323c442ce83e1040e081407a82c1029629523ccc79917693cfe3548cc71bb7376c5be4f11928e1efc1cf8f0d98ce0faa785c0c91bed37466e8840c9bb71a545e846f19dbe376a2dbc6f10b6d3c062c08df702961fc405b813f0582397274ec3db1db139de74e8fae9c9f2854517823713e5376e3548cc69b4f05340eb409f813e2f6a633c7711b0a2a941e38aa520322f22018c03114dd2dce2ca909c813f217c04f4b43824e00823dfc3c715491eae2e1883119891e665a68e290ee235fc7878bc8813b3c3c5234095813a025237bc09d0f7d01ce04e8072841b02741064003813a000a37ac09d0ded1b9e04e86e68bc702743cc45b7813a16da155c09d0f55027e4e582ab013e2ed2018c0311625027e36d8a55013e178c4a38ddb1549178e24b8caf1dc6400407b83d9128e178c19f8c7e8bc72efc2ce85730b6a178a19fc3d9075e0a4419f8eb28bc7102c37a808b08da178a04fc94714aa1b6c04f8a9d81fe20c42e18b4315491f56036810c813f16741ed9001195e408c003809f001e170c4188d8b1d0e319c0988b7c870b04c40998b728557369c5da86db128e376c6ad8ee7014a29bc31f8a9d0cae37a4338838505561f526edcd9317912d0e62180d901b62d0a6afcfd51abe04226e2c5b519a9369e36d8c8b176936962b78f0c972f16245e44b7b9142429a56cc589148d27262a98b6c9147) (ReplayFast.packedGroup 6 0x356c8b042718c5a32fa137c62b012244ea135ceb904d609ba0c6c07b098221ac246415f8bee13040af83af0c21057e26085f719e60fc407f84c106e60de46ad859f040a0634812827102be193c35483408c3f0ebc05e461187ea0f6c07f45f7898201ec4358a78891b170c16282f4868301ec848894485eb23bc7ff8918850f206c311422585220d020d3c373075e0a441128de107b239bc3c181a70c2209b417a82870bad057e84890a1063a057a22ac0d901b62d1a17bc61f0a1d0b5e76a8b4701b629f214ac4230c490a1e14a863084870de4143407b8b46130403d82f703b23ff4121840300be399c15cce3d1bdd090e2d184c100f60bdc0ec80d11ab63d547fe83d905220ebc32982d70db638f46de90d51bde0ae42fb822506f202e435e8ddf1cce1aac03084a50a66142c28785851bae090c2a58569186e277c249879305b5090e2d587b71afe0b6a0ecce6f0f0618447aa8291075e1b6c6ee8e3d1bbe36f486a8def05721aac775822506f2090c05c8e110a66221435e81d885ef130403d82910b460bdc7598eef06da0df686a86da85ef130403d82bd8b4638f46f780cb1d661dfc118ce3d1bde0a441ec90b301960ebc15c86db1bba4054118826d0f06396c86e83d905220ebc1be82f71bbe100c85990d6848f364c4de41a78f063d4441a419f85221dfc11280cb033e0df20cbc2470f0501ee26081971ffa03fc679853700f60ebc2d186db034e36f422a8e931ed6395489d80391d8e01e40a0883484e70374530419780f613041d7819701fe005c812859f07b6410c15e878d07ea067e18a82b6832f168c679807b09820ebc435819f07ae3bbc1fa85c30db6069c11c864f1b7a43541ca8197091a3b3475082730a1e144c22e90fb014a26ec89f884a891b0d4435c86bb0fd6175c2fb8e54832f065c74d80cb21f643d415d41e3a1ea39520cfc4c110d6168c679807b0b861b6c0d3819f1ed6406c28990fb0b5a02943db884b1afe13440358cc50cae26220cfc1a71b7a193c1d7862d091a0fd475e8393014a43546b590ab1dba067c03481e31095067e0cf87aa891b069c316837d215632fc3df8d932231069e24681a68c5b117422d913a8c2b143c30a87eb116911562bf8dbd0c9e14dc22784550fd6416c3c0850f090a05f469d45fb894a324a2e9c5e71b45108e21186070a1d022602c901b1d260222246cd5b018d0dfe32785d31b790af61ed8ffd1f660df41fa42af8b7a18b20d3c1a705e63c02137ceb920fa05620d3cab31b562972063c5690bf6274a03dc4c1075e01ec1fa83db01fe33cc21883c107260e4412b85a30db6170c8358d5b044a193c6de8239057a0ae405c8479018e1144137848c818f168c36d81a7018e14dc70141a78a620dfa063c1a70a2616b43db87b91afe1c8c2688f25055e031c8178a10821316b438b81088c3f12ac35f4603894a12ec24f808a8bbb184c33f44bb807600dc26d449f80ae016c78f447b8ace15a452d437f8d2e108c30f8462862f1ae42eb43139c323bd41a6418f831e229a12ac2871a1e09fa03dc07b04aa14c46794271875e167c435909b040a0634812885d1045095603d85130b5a1ee439187b71afe13041bc85a30a8a11741f8837306da356c12a80ff21f6029423f82710b0a13440638565062e0abc817813512a10abe2688b271e6629d2138c3790b46151422e90fb08e211f428985ad0f721e6c3db8d7f08620dcc12b83af053a1b6c6de868b0ac2177424f82af018e159425d86031941031e5e38f33018d09561d7859f10d6426c102818d2086409442e89b108f60af203dcd5b09820fc41b983790b460dfc252849d213e01ec07f90250b3e3a1c102407b8b4613041d7837906fe12742528d5b213e424421883f106e60db412b886b04aa01ec13884511c2a143c73a848c84ab129484f9091062643ec0658e8702be0e5c82b8011055e095436d82830c3e1a5a1bfc37f01fe0dfc26083f106e60db41d7859f2046410c14980a10d0e0af423d856086ff33cc2188d5b09820dcc1bc825710d6069c13884510b8612320f1d1190f7e036c6af41a7997e069c3df85690aca391a0d3ccbf21f64464052858d05e616ac3db87b91b0a1c8c71a81e703c60dfc1d181f9034e261a246c2c5195a331465e8c39091a107a5f2d02513630f6c2cf82051362028427c419f833e2f945f881b317ed0c5e2d587b70f7236146bf872303c60c5c7988f431421380e35e81da84ab380c12a850e9e03101c52e46878d0e0e5a76ac0dd01b22a826dbc3a5074628fa3bec2e7026242f22d3c1350a461df42d34d478ad236da0b4c3ab0ffe05a4402484d8b5221343db426584ca37ec7fa4217842e355242dc57b10b529de53b8d47151d29de06d80dd14ed3a6e0cb818f10693a360aa90a094f329e447c4065894a14240328e949d0b18242874e479a36284a18bc9d9062e283271aca17062e27926e9cd550f721c8c6cfd1570252428269ec215205d2a0e8488d3d214129d65418d1b14e9362e2b28a508e031c045544d898ace15a451f4d698ad2159451c4d4781b22cda69dc0cb1069177615c82bd0bee1772699c1830b3e3a6c0da4d0f8bda188a679c5a3093931fe8628bc298cf250c5fed02f11cd2f8e862894a977f00ec02181d4906b20d405c802096fb3f5c47288cf0262249a569c58d22292b062918b4a9537))) (q (q (ReplayFast.packedGroup 6 0x45aa113c65d1d0e26f42b48ba707b6170c6b9899d17922b3c7d982270cb208dc5c7499d87a6147432c8e388293167c766886b02ba052407747579df6267232ec56919dd0ba632f85691c750aae15585e30eae119c748411b87a60a341d385691fd638e485486c90f6e1ee43e1865d0d6a19043b4872301ae0ba408d81e49def222c50f4eeb8a2a2dda76ecb4d04c22cca766c57f1d993b663b58a449d9b1a8c85584a508e638025cbc587172d027653a809c9aa715a42c58e39213a0ccc0d98d529d7322cc76184ca9d5345844348e3f0736236273fc0351cfd3a1e1f184c09b1715a46c54daf9a3629223d0c6b51df61e846d748a38ad2228a73dc56722c62bb2719cefb125d21a62b4886883b33a1c01e81d8867716640bb86b506752d0e2bc8ef68f9f1f3c0a180be8ddf01f40e58b428c9b3a2c758434b82f60d2a1dec0e70c990eee2c083ba83db0e343774127871a049a0f0c1e10c9e0ef40628dc303d932de7668bd8959b075c0e980850a7d281e0ed831d03a927d6173830292eb0c6c3ee46cf8af61b3a40cc1d3010642b2375c3a1051a20620a1c2f102863ca2337c0850a76077214dcdb51c660a6a302c7930ffd0afe0418d9a846f08dc65b41e1940e0afc0f083db1ae6181453185d5044e170c5cd8b45196e41145a74605857e3bbc5034343861a0cf63758f42857f15fc0f08a07076607b473085d501e636c4531833d017a0d0c14c8f49053619843028e5515b907b62e18b45198907865918aa703da07847548f55140d07b60f08eb9140e0ecc7b3857f1e922dfc8748adc83c32c8c55381e107aa273c5cd907f0e6620140f641e1940e3bbc50382bf1d522dfc7be8975076615fc7a490e907420f544fa8131159a195c79287ff10061c8c3eb81e11cf612643ed866e92eb265c4ba821d07663b6432390e69db3265c4af8163138604ec62d42bf940e0ecc4228add057e08745bf4a07940e2eda76ac6a321213b3628f8bc09d733aa45534eb19d063d342424a079eea281c8324ea9969e327c5e642a7851a08c47e782a68c5318a41a84041877e160c7a380409d4b02148244ea19a663eaa177c39505de0b7a531c6c114c6332240cc65f103133ee041837119f53a6e6ca8fad0b0a007267cc21d19f139d63658c509ccf0b9c1aa8338816302c408b4e6380ea0082723c083022d08463958ff08007000c09e420f841e08443b44e358d6a2692715c0d11315387632c91029923106c6484e11929e0d7c4a94b3d87562cf26d3cda7084d0f961aa82e707c925561aa89549c07364c4bf4df3903e26aa123c24712d51b3e1de86cf2156278a325c3bd0c9617a43674de58c3625da6f0ccbf198210fc65d4dd7939636de13089a49b4f012c3074da398b612d465f4c13982a1b946094d8392ae26b409d89908c1f183c70c82dc8def046437b4d7d82d617625f2c51d0b160f3c35a81730a923f820b9cefb02e62f926b5c77910150ba61e990a90eda1ac435982e891230a5c010487f8fce21fc07588911cc621841c680bb0f9225c47944d5f8ca63dfa1c2c385144604d4526426d84da3c8a69dcfbd11cd343e450848c864b0e541c7832485d30ba41554c938aa62bb261bc55316e10bee17d90e2867b0f5c19e87dc97e33bec5f2c6b51e692c9e52f88f895a303cc1ed83af05223acc737878315a2377c6ee8df304da3f6a3b1c763170d2b4607990771b6129d677d8a0d1e1e292252fc3d51bc9274e77d8a8a937729f432f8aa093631dc47c349898cae355a3e0c7c10b59261e1ad893085b70db416d495187923e1a142c2410509229e1208eeb05ba0a644538eb0928b03b4078802092333d0c52f48b59ffe2dba453c6bb0cc12176532821d14e5212e7ff8af88eab1e543aa483d8cb62b42415c3cb1ec1208e2c588990da11fae0b591688f5708dc558479387a644023c6c83d219d1e064c1852316351df61878ed88ecb2a5c293896a834b2fbc62d81a519011c6e50b8f9f15cd1c5e7ff8b468e07448475289b68d7f0ee46c1467f87461df2318c3751b4d0d261ee83488c5b14546be46258b1245e230ac17d105518461cd8d6484c3139471540e984c203a22fbc3991b6d1426044815a891b0a44775407b820a01ea243c3c71c39108e28a848686ff0eac7b8437384ce1d9200ec0d100390d0681f880685eb15a41ce85ce857b162455040038e36000a12fc52314a108c61e28f8683b300dc08b41998cb22462020c233008200fc0cc419f8d461382026c443009902262608089033e46240cf80890982168c7aa8ffd1c7a076472d83d905220ebc6f787032165067e26080890b46097c8438369033e08c212fc4c101120a442d182bd04be1b6a15ec4c1057a0222138c65722f5067e260808907b20ebc0cf426b831a23e211cc6090a11089e7b1826a82bf057c47c41e383c644ea0c6c227123d057e48f8e45127d022603d84c101123ff453c408982be13041d785a3031a1b6c11c8089006a00e432782ba8473057c0c685a309821b6c2e18ecd04e233cc2988f6b07ae1f746de823906861852138c5a30db601ec4598cbf00f613046ad857f22c209c45f2886a84e3162c32a82f484df1edc6bf84d0831b057c03d890504e2063413785310b461b6c26083af2276356c3238e3d21421894855837f007a3a1c211427180f6057c48288b304e209ba0c6cea9031a) (ReplayFast.packedGroup 6 0x163432c84d104a6355c3ff82e502d61c8c7838818857b007439784c1015e0af4552465d9e8a055a2edc1690089133e10b8b12857b02ec0ad85690cf605a624c8e508177056c7a28a05193e291a057c4c1099e0af439781690e1a216c1ba80af136100a63dc87230f6e36141d38e6903ca029401440af828205347ac80af01761f2435e807503a505a639782bd099e3ad42d1882b02d23a3424e4169811244b42ed865d0b1a0bcc0b48b3090570af4267872f1d6a216c56082f3042e24fa32ec2f3042e24f22edc2f31055133e26082bd0bb61cbc7a2865d0ace275428984cf0f7e12942bc8e4f1c3a2562727c5271506292270ec4d1167a1ffa4eac5670b1a195232ecf450cba27547af88050e6639145e789e1902a393a4eacf450cba387407389d51e8a163440a8e748cbb398c073865d13c2144c7af8e4f14921ffc25286a30ad21c8c753812903ca0e9c58b465d9cc6039c32e89d593aa292a32ec58d0cba163473acac10ca9398e1e8858d03f61ccc4028f5e93c327845924e4f903e1efa70ec3d10b1a3e5a618c7b70b592a0e5418bba93c3327c5e745db8e5e1c342d185db13bf3b5424e45db8bb626c656084068bb716344d8854b0aca277c32d85da93bf2fac49e49b193623ae46d587be93630f44888838301ce06647ee45af918a401448442bd89821cbc00e85af0579262e03e8e628b5f168c36d8eb510b62aec1ba83ad07ea0f0464b8aa0857b1304397801d13160af44d88f4513ce16bc5548a830eca19ea4d8cf4513c90af67a282bd0cba44644d889d58ad219ea4d8c2bd13be27842b2884c9317262c04489b10b9a27524d8c8f9057a3e7468d89de93170224539898b1e0644643c68aa893173b0c55185651d8616be88c867a86ff0e742c683c5046226c43b9837f1b0a1c8c4c585ae97530f442c68ea896ab0eac2c68383055a16a46fd86f69663207c4a04ac18ad2159440f8a44910736241e8858d070616a415680e70f7228dc5d488830e462c2c37b49e78ace15a44f34abb8ad215944f04a958ace2a52514c7ff1e1d05a60b48f5e944718fc1d48e1c87ff15a41e8858d055a0e0c2d4804f01be1ee46bd8da907fd287e1c180e7174d1fae1cd8e0c8c83328c04281290fd6076a014c129005118ee1cf85670a2a3a222dbc5671b5616341ea851509421b247f083831d22190431d86b10d66034c2db498b8dee07ea45bc53719451bde02786f703c900a61ba83ad03f207ec0b580d103a6206403a807d072a1f444b940038052000a444c36b03121aec1a686170a1d1f4e24c8b3e8e5f007426082371e8a29f450b85690e2d0e061eb8eec846f247c53e82279b262d1a0a4c6b508450076743801d02922ca46ea8b3a82930074743822716522cec2d186db131a30c41ed85a3046e285c0a4838115cd05261ed8d73075a42ac0a48edd05d60da473a4381958215a42c585a90f721c8c1fb8b4a844f00745948227003a26341c087d30e5e356c28487d3075a16b43dc879b142e2f942b48b3305d60da478e8b511b7a20543458e4d16951cbe397891e8fa714745a6472f87021cbc2d687b90e461f4c50b472f8e5e3b723e9cfaf15cd1cbe59888b687030eb40058089142e247c5738f9f168d089e00e8e871675007600e8a29044e0f4c39783db0b460e041d79173018a0fd436d8e3d1b7a45ac0498ea3022e37c406884650fa62dba1c0c01d0e5e28a411383811e1e200c3a98af307b6168c16680d10fd205e40bf80bf0fba071c08b43819dee2bb432c84d1051a1ffc4018e9b1af61d4c5aa8da907022dc455d83b31b95089e1e9858b145200743978889075e0f6c1fa85a3018a2dbc787865f100a1b6c71e8dbd22d6024c08b80d10932262c1138e510e0611942cf87de91133d145118889143e289c78788050f2a350c4cc4a238b1621ac0688e4f1e1e200c3a982cd15e5287e2e68a2291130f4c4c98a1f16da19642b488889c9f2bb46d7c6590f2d227e44f8e929aeb1b046648c478d6a2d623d9c5690f652ed67ce8af2975b3e7c5af4a29803a3a1c5b249fb945245e44fd472f803a24a400e872e974739cc0b28c46953b1ee431644e18abe13824f6cbad091d15667788fd3014a2a72270c5790ab2138241ec513211e3942415c8e911b220f4471477d948a3e8c588476f8a3a26ca00ec01d1baa13022a4cbb50a362e8a164c5151f45089e3ca876f1aea16920f8c51514a1026e7d38a36803b3a1c113809b0efa25840f8877d0b160f6c2d1870d046e3bbc1ed8d731492197c78788030ea6282416680d110d60f4c164882b0a3a0f6c6b98a491e1e20143ca865f13da05cc2a4801c933b1ad4519482b905628ca164ce4f05911df67a281f1986228f204dc2271d0e07c404d8daf11cd026e04d8f110b463c0c78c9123116e056c2a085c316621b044ce865f1a361df204dc09b1e2324e4780cd1b174d26765f28b8b0aca101a04dc09b03e325846ad89bd11a23e9c4c1409b875a0f6c2d1899d1e06356c45b85810fe207c400591230a82011459886c11e02197c68d809b0efb3c346a8409b81361df2780c04517ca2e3a598c3db06d22cc47d2499d933a0224780499d933a0112786c6b512613c065248a091f4e239a4cec51d12eb29248ad8f0e801716043f8800b03e100762d2865d22461e04435828d0039197685586371e2d08de6de864f12ea)) (q (ReplayFast.packedGroup 6 0x130e0ee81d30a2644a2249c14d1a8907ce06481f28913159c2b28b1c88df2c1428a8b0688cf1224279445d9b562922226c9e51f3e2a821ffcfff127d0fee7ff90b1012a3f521b4c1f114a90b7e16f8b20865317143748e3703e10c762d687b90e463e244f243119fd618b4501421194122c9457f82111b310c3e2b3856914150bbe28a81f11f3e2f1a16fc51516350b660a683b705d60dac85642d381b62b4a163c177090d092e899851519ca2e4a117cdb102fe05e43cf80f307c201f404182d883ff36c40bf817901e602fc08b41e3956227dc7d7890483773bec5ca41a58dd2168c2e281f10a2a0f242b484cd0e4e2c6a0cdc26114662bfc4988f9f171d05861488212801f003c17c82170b461b6c14886e31b7a193c1fd908682bb38e47f08383058e0ab206bce351395025e2d487b71b0a1ee41ea8e391fc23f5485880d70c5e17f435884ed0bc63a44245809708cd03c62b38565138d031e6d58bce81773ffc4bf40b382520672047ca2b033a2bda007c5a312d202ec2d1800f09323944047400f833615e42d184a5001e144c36d90ab0d4611dc26c40a3852e03b423580b30145023e24c8543197d003e17c82170b46003c76086e2801f0be410b85a3033602ec00786e30db60eb41ec90872156191c76a862b011e1ff40d2815d061e0a5c01080f10376141406385ad0f6e36146bf85cb02c1069635190ab0af211dc700408fa1563b54747808f034a385407881ba834b1a8c2528ecd09f63a9a0cdc0bb03361264381419b8b46066c2a28cbe8337126405d40c79caa1ed489d40bb818e02ec2d186e30db63bbc0cd815b0a3a36da0cdc5a313bd033e56789051b26299205dc0c7034a168c00786e31dde056c0cd80cf0db642ac2d080bb08de130a05dc00f05f2085c2d180c70dc63b0477781a502b636dc360869d0db642ac1d686470d460f640f18f57221e0b7c06885ad0f6e36147e180ba83c736dc35190ab1e06003c17c821721ee0bbc35f836921f6458459341a5818e168c4ef86da818f168c3718eef018e056c007819b2246168c2a080cf990a394c6db40c7819e031a0b0c91914c1033e2d181610db5031e06782f9042e0f640078ec1018e38b422d80d10b5a1edc3dc87b31afe1c8c2f981e3034a176c4b041e38b5a1edc70d8abb09260ffa063c2f9042e003c76080cf08b6034487b80c71e4e078c0ff40c7a1ee031c79381e3a2763b4465f40cf9dde168c36d80cf02c30be410b84fd210d033e067800f08b616b43db87b31afe06940b08c38834b3ccc460416181b63d0c4b340cf85f2085c76085a30db60be410b83d9075a069453d864905de31441cb84fd05f2085c14b85a30db629ec324800f08b6078c11780cf0652058454490fb0b1645842d483ff0f65078e22d85a30db629ec00783690b5a1ecc23f90fb0899031e2d68dfb018d069677785a30db61a6c35086cb05f2085c1ec83ad001e16245c6831d06220c6c22d85af1ed2069416c824b1cae16b43dc8723018e39541698396834b116c2d78005206a18d400285a30b5a1ee439180c703c60b746fe86170a1e127422e81a4889b45841ffcfff11f1078e72b82d303c5031e22680c707fd16be7479077212e0a5c06790fb108245842d788ec8b13168c17c821707b21f72125ceff05ba092c31a44f98792354a270cebf0f71133e60a8c130dca1a94332444d91f6240c46b83f711850da601c912685b3224481a419f84c228d20cec3a70ad20792007c5a30dc60be410b85a3001e06741f085890af21ff4450815d082a08142ad819f0db507fe267894e833b1fa4007c2f9042e06741d6844d09ca0be410b83e10b46003c6b983931dde1b6c20582d90b121a8c8558f570652397c0ddc47f022d067607b81ff075a113427283e10b460fd47778e27033a162436d85790d4613846d9400f85f2085c76083ad089a161c27282f9042e0f842d185891e0613e41a983691e421fa42ad86db0d8205ac205800f21261a8c85588150c8e033c7ab8689107a0b7c87d839522c20ca42d481291c4e1eec031871d05ba06ec6da913b1185162622684e50b4622ba27ecdf708fe2e3227cc2f91ae2085a16cc39505b1113626082f9042e168c22685d51dde1b6c45790ab0c6e2e6430e8bc8889b056c226870c892716b43de87150b7d0ffe1ff89f6889b113443584c0889b168c24e8ed50982142422683ad001632fc22dc8b30f021efc7cf825f84be258217bc2f70a1511362d182f9042e127476a83ad0016144c226845b0b5a1edc3c787b30b1203442bf859f075a0f8410284f909fa1194234846f0926450c4d786530c320b4434090868f671ee439189bd178e29241fb8b168be744c44fb83ff099d176e7cf8982899f230c3d9896e87ff0ffc0998ad487ff27dc0f283a715610ed624c8542872703cc1f08291076a203c062902b0be5085e2608eef003a00a410b896b19ca269215ec5870b56159c4e8421780521304397801d042e0f447f28733100a420a10bceef01772f9454540af8f6e35fc4e940298e5e007426080af0b4600a405d86db0a1237241c98212817702ec552865d152a085c2848105057a176c5e5889b07fd0af632e8a4681772a9428480c1102a27844188ac1182d00a600e872f098202bc55282bd0cba00a45028569099d00a61e8858d017615a41798947005216aa172c3a70ad2) (ReplayFast.packedGroup 6 0x77e1d18b2b15c22ce459b885305ce195c7a187ff10061c8c1c487d703d20a8433841a58b0e2b620a6c515109904f64fc821d13d1046e2d286ed1741038e11781fe81bf14744b540af9e862a82047ca33009f05dc3d040298cae19ca001c0af011e013c00180af05f213f4014801d0e5e279c06f8aa913ca16bc0718a93078a458a071c2f9001e05541ba866f152e146c08d404f801e02bc7f3804f0ad2000c17c84fd003a2792027c0af0d46000c17c800f02aa13f4014801d009e144c28d84df08222a5a06fc2f9000617ca027c2f909fa077a001c04f01be11ec00140df815e023e7f3800e80070be427e80290006023c027872f07a2003c05784e50346037c10883a901c6053409e40e38b0e06940714211977210945e7414d8462309c3b8820f06fe292209ec4990a91038e4738e0d1479037e17c84fd0052000c28d804f0e5e0f4400780af02aa12c42c381a3027a0842001c00f015e3f9c00185690ace023c02782f909fa1cbc6c4830f04621dc46c28e451495000e057800f1fce0be427e80290b0e16a43e187790f721c8c39783d1055a05d43db838301c6037c073808f009e02bc258800f034605341e882f9001e068c5008b0b0a0a07940f38863000505361188882811f013c17c84fd0e5e0f4400780af02aa00a4272801d1dbe0eb41ba808f0a2611ec0a684c303ae020c03a82ed229a42b20a6c04f015e0be40078edf09fa00a4047847b075a1cbc1e881550962161c0d1814d1e361a2c10881a514b6239c8a8872b201d08465928a09075616246cc414d9dbe11ec1e881a3029a069447382d3149106961e884b10b0e06941d3894b0b1236a20a6c51b042204f6587868b202d023e00780af1dbe013c23d82f9001e0dd41d680af09fa1cbc1e88155055a05ac047881907220fd2047c2f909fa00a42c385a90f7235ec39783d10706039c888800f075a02bc76f804f0962068c0478f1b0d1604f48a88940827b245446c880d16a9023e1e882ad02ee444449982e510262d52027c2f909fa1cbc0578029001e20a40a6808f009e146c10d813d04621dc46c28ff120ce2e2209ec00f09ca04f210dc2f909fa00a400780af1052339457f408f85f2003c0578fe7029a42ac31b86a3077213f439783d102aa15a451e8a09051a08c41cd82a70ee21da410d9084809f0be400780af1fce053441484fd0e5e0f4425880290b0e13940d183830b520ab406f87b70f721f0c0bb8d850e461de411d82311456023c73480ab009d08ee00780af1fce20a411d89fc829b003c05785a306ea3fcc1c887dc815f0be400784fd003a02bc0a68eb513c9053616c814d05f213f417580af0052003c2498a5114b618ec51e42d9829a0bac17c84fd0052161c272872f05be0b6488d85150b8a22ec5eb42df89122ec43f5888e85b30be427e872f005205342c385a922221f0c49c87790462244a0a6c0af05f213f401484e5001e0dd416c82df0a260da428d8515029a328c5de42df85b20be400782eb065213f439783d1015e00a427285a3055a05ac0bb82df029a3b6c51942d985f2003c1758329015e13f4014831105b10ca62b1912c8623139475a836885b30be4007837509fa1cbc1e880af005213942d1838322220ab407388e702d605dc0a68631098614fc04382d912590bae17c84fd003a0bac057800f1eee2792175c0af05f213f4397800f05d63ddc18885651ad2280c11887711b0a3914522431185f213f401484e5015e003c7bb836905d61cbc1e88587070616a407387c30ef20c441188a3686230be427e802909ca02bc0078f7706d21cbc1e8838301ce2802175c4fd015e003c7bb8d8b05f200a439783d106220f5c17584e506d2003c1ba85870c3216a2188c4e506d2362c156817714650b961e882ad222205dc46f40af85f213f401484e5003a02bc899856903bf19ec39740af815e15a417c84fd0052161c272872f001e068c1e882e503be0ca4289851b0a2a2f5c4528bbd06fe17141ba864085cb0be427e800f06220dac0ef83b9015e0b94397432985f2003c0ef856909fa00a47f587b90e46451409485a309ca02bc39783d1055a05ac16f87c30ef208c450f431185f213f401484e5003a092c0ef82f909fa1cbc1e880af0ad200a4272800f0b460e0c7f582ad01ce1ee43e1816b02ee1c8c3bc9145046204a45c182df86ea2b320efc2f9001e13f401484e505be08ec39783d10ad20e0c07381df06221edc19484e505be161c4348b0286530dac175838084770be427e80290e5e0f442b482ad02ee0e0c0738af8834b39dc80740af85f213f4014858709ca007405791330bb629ca057c1df05f213f401484e50e5e02bc19481a5175224e2057c2f909fa1cbc0148569015e185c007836b05d608ea057c2f909fa00a4272801d099a44cc0578fea865315a40ef83292221133617c84fd0e5e00a42b485e309ca168c30e84cd07a20e0c15680e702ee24b230ec56903be0bbc888423b87ae0e9c27285a30c3a08ec266461d9fd6186677687b68c2f139416f9111122517ce27e801d14e5178e1e884e505be444415681771211176e7d188f88b5f161c7ce88f88b4301f403a80a3004116263f687f71b0a1bfc2c4413da0ce1522027c1fb03f2013c08c813d0e321b9c43c8177110d16260fc85059b0a07ec10786f689fb003c27dc5a31eaa1b8a26cc58d0b55))))) (q (q (q (ReplayFast.packedGroup 6 0x3ff40ad4017802e006407180030b461ba47d580bf01d614cc252859f0306142c699806101fa424423580991c16436205fc533094a167c0c1850b07c2392c699806101ea02fa075c533094a167c0c1850b1d2e184c3ef84690d2e42448b68d3308e639241c58a7a81c7006400b85a301c60fbc7c1814f071a0e2c82882090a761272071c4c107b6168c0d28019033502fe442909e808f146c35a821a8033005c001804700320276362870c808f15e46ca8fad0fce060467d855d01d61f3c0a1864d0042221403e90da8033005c023801917b6167c0c18533094a142c0da809d0bba424200cc017000600640238b51003a2e741e982e71df61ffc8718b24808f011c0018017003200742d180bf07a61b8c7fe883106661ffc5cc8793164102fe00180170032170c00e85a309ca1b0437183b30c8e372c126822d017e196457f8cf9158902fe77d87ff0f261ad432c87ab1a21011e00180170032168c02386e31ffa2d32023c017000600642e185a309ca1b0437183b30c8e372c1168b331116000c00b8019003a011c2b486b5168e086c28d87d2808f28444ce813d0cae33fa00cc579097236c4079822f014600642ae817f02f20b040e280bf082a011c7238eb0813b12947504019897236c4051855b02fe05e45a14017802e006404e81ff16963e9c5e3409d803202744a1401781c6005a00cc5a30032049c7fe86de824f006400b80e3003a160404e81570a2a12840a681270fe204a442b8b510942145442b858b0aca21345e74127824e14542b283c917f238e45e7865f16a1053649f891f0d06252a0a4c6570331006600b80e3013a00640ab8ffd1f5603440a481270b16245c485888d1269052600b809d0032055c7d483c11f56052c6f580b705823dcc09f80c901c600742c58565073205242898e3e82930184877850f06a61abc6c888aa80333dcc09480e3094214542c585650b4a1ee43de879b0fae12fc345889d0c6e00645a386570ce1049e5d38b3b1f4e2c22071c14b01c605e45bd82c081c70f8472e8205027e06842ad8126813b222c00b409b80062bca00bc0171ffa027404d81490cea08c200bc09d0136053400b81ff1f3e2f142c582ef1f45005e0a6801d03be02742b4809b01c6000c48d8947121e24dc128818106de3eb449e8017204a197c0b383fd182d05360ef809d013605241188b97029a2c445e282ef0ef905361f0856900063e7c6aa8b1915de1edc3dc83a31afe1c8c77d81e515f604a40c0836f03ae053428986af043508c65828f9f174907fe5718d1b1621077e04e809b0292228c58d41498136038c4a1409d94a2026e07185650136027469e858b000600741f081ff03be05240c0814d0d5e08c40ad858b000614547d1842315d908c64a38423124907fe0018ffd12462eb45754149800607fc0a48af11f3e2db20a4c58b000614547d18aed02922ba20ffc23b128d077e00186e912460b24575409d813a026a08dcf9b205d02761e4858b0aca306204dc1df023600742b280e30b1607fc04d8ffd06d202742d487b91af6103410882cd1415027608d858b0aca0da42d487b71afe027453a8a1483ff159447188e111b6197c7fe8369182d077e08d83c9003a0e642b2858b1c81046e071880902360a34374411b8aca202407183690336046c51e83e1030205343578423149105361b788b0823728244048b970b521f0c3bc895081df3bec50d40e381c600740a68569074603bc6ca818107be161408d836f03be144c2d487b90e46079409481d30106227a0efc3df03fd046e077814d01c608c42b4811b003a0e8c2b48b4b1b2a16140c081df1622197c84e8c1706be144c15f8aae83bf1dac5e340ef829a038c00e823101de3ff40ef8b9116322f141508b4883bf08c41308b9281df007417280ef1672077c5d240ef803a03bc1aa82de81df162c7d483c10722060c7d5856917660bd409485131ed203bc0ea42e5803a0b9459c8b0517562e143758ba485cb0b945c88b1907ca2d22172c2d905bf2bec596876b17150b6677d8d610f89053607182311406284c0a68a2d04c229347fe8ed91471053611880e31426280c522876b14720534108912c8463038c00e82d9205e1c8c3dc856504623ff45cb85aa8463007481787230f721dcc3908d7f07461594118811b1f520f040c18fab07d20d4c2c58f3b1fde1abc289884303b603be03e80ee8463007481787230f7218b43b983a30aca2e5c2d485130a42046c1e483e904620d4c1af8181057e076c0428ac884631f14597823115f90b6616c80e30aca053450b42d9947a038c5048a490ed6285a04dc9ff0136283a166c8e914323e9c52542a78006289a150c6051e1d0a367fe8a5484a324bc3028e32847724840a489248437195c41141ff83020afc0ed825100fa0bc479641a586de1f720a6c0e31ffa07fc26887ff1af6053450190cf14a5053626888030ea61ffc6bd801d029a3eb4068840d059a282a0a6c1a5013a1ffc6bd840d1496053452b41ff9ffa038c1b481ff04230ecc74941ff834a226404e41e98a2a21620efc1e91451046e2c5811b1f5a3ecc0688b3b07a6196436a8803100a1d4c3ca82cd08de169208dc58b003a077c08d8fab1f5203441e086590daa1ffc401880503d21d4c3ca82cd09321bb4580411b83be162c26887ff100a1e540f48499023507a658287931709) (q (ReplayFast.packedGroup 6 0x1bc2b28027018f244c6d58b1681370b34013806f013616342b2811b004e2822047c3a303f901be00b802714e5013e8bc8b78804f013c037802700e7364c5e3406f804e05ea027c08f1286009e2608017000615940378027009e092c1048073018e1a5420687ed0fe61fdc6bf875d0f2a136426083b1002e3d9454583cf04760ccc5328f671375031e2b280c7155101ce1d88565150a16040f7813f00e60dbc5ac83cd05a62dba06ac8b9149102ce7cf8bce809f009c04784c1002e000c02280b301aa013c12883a9150a21cc2db404f95523d9402740d5898202cc013808f008a000c4a5892903d204a467840b3804e023c02280b301aa09442c385151f460a9a06ac0450b0e14547d18a5a8167000c49480b303d204ec47340b397c623a2039c14b1bee02dc1314027841202cc1258deb014a159400b8003011e01bc68087bd0e2a042c06a80d3021e1ee43cd87b700820bac7b9813f0252009c28a815722e21abc16440279b0a0e842188565034643a41ea91712162083c35782e5094205d425e802700e502ce1048003002e1304037824b05d615942c582a501661692177c61503b502ce00b9133000602cc26042a5874237ac0528f7302520ecc3db87b91afe1d243ad8f3114fa3d9c532885d05520a9431b838706122272175cdeb014a15945428d010f7a1c547708b6e85cb055c164c7310191092e1048565049616347ce845c8497082400b844c8413023c00b81a191f215941ff40b39ee604fc6f58fbb016e032423f82630e6222741b790b680df000c03780b30aca2dac5e1840d0fee1e5417240b3802e01bc10484c10342000c02083b10aca2a5c5b582f3167e3d9c059406f841213040d0856500061484037824b222215942c685a50f6e0b241d086f916a20f647b2908917390b261648b8084a70874644424b800601bc290801715522a146ac86f880df082426081a100de37ac2b2852122220ec46d582eb0aca14842c685a5014a1ef438a8f911b562b3a037c4c103423dcc0018041041214841d88565002e2a14260801705de3d9c3158ce114ca21740378cfd039a2ffa104c08f002e23e47e0858d0aca16940ffc7b71afe14447ae41a180060684290830516d507f62b2813b05e906860d0801703fa15946d587c1149107f62b2831c8343023c00b80030aca162c47c85a90f721c8c5fe820911b906766108a98811f13047a2808e83033ec444e40b3a1d22b2a047c1a1011e092c5eb408f8342060418184c103fa023c1b785691ffe07fc5a087511715023e0fe8181011e144c059808507aa0c42059c4c1076639840c081fd034202cc047851300060f54188808300fa06742bf8252833b0f5c7ec812902ce06741789068862315a42c684c303b604a40b591670339094e2898f6b0c563d2412e8ad483fb068452840ab8b56101c05541a1830202cc181808f0982000c2b285210342094c0fe902f218a1c8c3dc82df9aaa2f3a0fec58d14b6433c3f68d8503fa0dbc1bc82de83fb021475288b702d605f40c48167146600f41e681fd022d094e63f8a428343023c290818101660c0c260830504a60c4481787230f7215946aa81a086230c4475241a187420d4c1b78379159e06845c74311a05e1c84187cd851849094e18180b30302023c290830509820ecc2c6825306f227dc87484c10766000c2bf8f4884a70e847308ea5142e062412982e714650c162b28a43205e1c8c3dc82e59aaa2eea0c0c01715460604181808f002e148424c82e48303005c55184c1076606040598303011e005c2908a97061e162c182430f87420d4c1b78379151621744fa4305874239847528a7d0312094c1738a8a849718945e340b3860a0c0c04784c1002e362c1b48d3d17a2146c5de8513049606d41b787210166328a182c08f002e44ca181c003002e2a146c588b485eb163427085a885bf0e843568a3313ee08ec6f386c6811f023c38642319c363fb20d0c2e7043a0c0a047c4c11e8a023c11882df020a362c10484c1000615fc17a8a170342292217ac3b31ece3d244fb821d19ea14dc521862b19110b7e118810500060b7a118c4c11e8a005c26083b304622aec1b78e6105df19ec53e42318006005c2608a8507420ecc4f28aa3151615fc2c5813b05ce094c53e8f671cc23d24532885d046231aa027c04f17390bb64e98aa485d73d9c5a3408f811e0b367a284c0811f023c896801700060b342c682eb0c4e16348968a5b17ae3e8481742eb8b1a189c5c042cd950a2a8c55289e5059a2aa2172c9dd107e2a62166c13b03d1023e26083b3059a04141048e9314a2023c52a42df8412289a166cd8b09820ecc00b8aa50b0e22648418efb14fa3d6c54542c98b1a45e211dc3a1043a08ea163c1891b3509362c5824c857f364c5d3428586e20a12150c57d15e90a365b7840d178d094645e862c849b0f242e7423b86ae0c12118c1cf19e9074e0ed81d30a76059a0bdc0171545050e0bd8142845f3ffc486422d903e2922104c58d0ad216a433d80aa83ff0b0c2b4858d020a04662d580ab8f6e361485887b90e4615a41d3819d1cd202ac08c81df9b0a0f5410783fa838b005c53941b59b0a35fc75590b083430f4410c87550779066e1aa82c68303005c4f2413d93b640bc548412799c22a5a071ce8102cd02fe82c8e06803315e42b0846b1685005e00b801901c6) (ReplayFast.packedGroup 6 0xba2009c013002e041408d84c10016055c28e817884df457c405417984de16b200bc0130236007400b8179060625d40ccc5270932290a0bcc01700260f4c08d801d03320ccc3ff87231a75005e08d801700260f4c0058f45128e066428e915b0665005e009811b003a005c18184d102f2201a181c3d31f7a1c8432c835c802f168c00b8f750dc1005e00983d3023600740cc8333100e1de440589388027005c68d89bd0026001c1d78017020a142468d82611d262e3a174c5cd14910b7e74980e584c21b04664899d044e2e4a00bc11b002e004c07282df0b16134440287950b56007404e83d30a9615a44ae830510d6196471542df87a6458464b88cc8497258c81789c681cb004c00383af00121424749824a8027005c0728f010b160f4c68d80131491039600b82df023600742c580e485bf0f4c16f89ab05d2255a16fc0091271005e00b8d1b05a626f200bc303002e0c2c0048d5b09a20d0416f430b802e159c1698cef1199005e00b83039e8a0baa0ccc65f0331005e08d8303002e00247ba8d5b137e26d43b58984802f142400b4303823603c4175c2d311a1005e00b88c511961dac466424587b616041d88df70fe208845d1422d8aca0c22113c245205d046e1168a7d023608b417583d3045a26ec71d411b844e002408d822d150a0c0c2c5822d044e0c2c7a28a8f1e1e20143ca85ad0a4e1264546430b87320d844dd909c8607089c004896b045b08b4397858d06060c2c188c56905e50c2e185822d142d0c2e113822d06061cbc2c6849906160e6440583610eee42743ca866310590c2e7a28499166e2cd4293886e860708b41138009131908b62e6830304590c1600489588607207c113800902360c0c182849906222da418584d0862316340724303903e3d1418184990cb22e7c7ae830b8a4e456a184c3990f310c1640f858d001203944c943039e8a00246f942f39f363ef2113c22714fa29e411387ae85d715a44f2422785d6089c5f582eb923e196483842e59cf62dc2018c7b9082200c216fc9ab0c4a25f2169cd5b000d0b364d98a3d175e001c8178509048b1c8c54e40b586e20d2c05a818504890b2600389648583001c4be8fa312ad0ac645c8bc6854f161c33c400380062bc43128b6c807f00fc59242a59a2e14c424e42939f7a1c8c3dc856905bd09ae16b826a8513003c46342638c160d32128c72302a1092e130893084771c9438e81be84673fc45c742318d160862117cca91f02318a10cc3a1043a0d8c185421788523b8c030820084270b041014209826204d451c41fd8aa2123a0f7c5c301e2007443e851d0012168c0f784e50d8207f432d899d076a35420fec855141907be2e180f1003a21f4004851d0b461f9c0ef865b093213942a184291a96106c52141df90fa285a078c009013a00744cc83930005027604e84e50012077c7a28f75136a26fc4d1880505b21e544d3887f01e22f4c10c41df83be13940f4c00902d1077e26081d30ad2161c27280090b4612642d285430f6e35fc26881df076627420efcefb09ca26344d289bd136e36c473080bd1bca106c7718ee91a91074e0048960803f007c4f241c98f8605e66b58a3c82070f244e88047057903961cc882e81c300244b5404787461ee46c787c28013126400385a300120a440704009808e00242b48407167d011e00380470522168c070c2130db502c62c585690461011e00484c1008e17342b4871714f9011e2c5800722ca0ebc00485691ffa372c05880d1008e195428d8b99066a2b6a023cb471666011c5a64095812a122c07280e10f161bd4276867d0945030654982b1155102c61d783db07ea1fa40bf8179038e02c2049c3991e71002638681d3000e13040628dbd0c9e45ac004831b1d79002606080c51b7a15fc327916b042612642e18ebd07e20a4c1bc80931d8e225431581170012001482c8485020615747fe81c900320da433641d382c2001a0b9c59102e507162b58c8c834f13943b1417b8ada39320bad0212081002e1d8800a8297068c007411b85f2085a08cc4751add042e2b285a6818f15a438440bf86f2069a04dc53b0822455c0a88129014a026c80b85ef017d02ce2d587b900631c8c6bd810a804f009c2c68569045e02cc2d587b70f7236143918d9f006102ce6d58b0c804f15a40018a6714d629bc6e98a68800f02cc0138017000e29cc2b480c68167009c2b480b30b1a16ac3dc87230f6e0414003800302320e8c8ab8151026e04ac20381de82333ffc57640b3800e0712013c0070982009c76f8a08813714ec80b909f094e1a9a01fc0b31295001e04d803f0b1a3e74003856907fd026e003809b0981001e24c80068217156459e4007807e001c2b484070b1a3e742b48118800f1304003809b807e009c76f88e70053364c52440078b461b6c01484c106f2009c76f801700060ecc05e8e61000d00a6260803f004e00a42b481050b1a02aa041ce191ca900a676f89f71486292430d8028807f00fc26080271dbe005c2c5806f91f23e744f2403f80de13041bc80271dbe005c00185a30db61f741d983d707b2001e003803e80df12642d186db0006005c2608027150a0ecc2bd8f490c56299454b885d1911018e6ee8232807f020c144827f0c16385c008800500c6074c3238622800f020c1d986470466001c002803f1f91009e0138b1b0136))) (q (q (ReplayFast.packedGroup 6 0x1eec38e87b90e460c2c00a80130dd2255c7d98209027a06fc1ea815d048227ba0b6c0150f721c8c633407b8b1601ec1e4816d10d20054003819d0aca09bc4ad419d87920e6400a80130566093471c86af06a60d846af8e1082db00546c5801305220f2471c865321a2435203dc58b00f6059443e8227119e26b47d1811f1301059603d801502c6139400a85a30a8229440a5813518c5052e00a8960823f0ecc0098291017a4352085c015147901ee00984e5098201ce1d98007052236f43278fb113c606b474f83490d5500760099189000d00566ad8073079201ec00a801d0296042c30882e48217356c03d8073002a00740a582a080e701cc7a28015003a052c08580731e8a005400e814b00f62d9c2b3858b0b521ee46bd83bb219e2baa085c52709322d7203dcf7500e7007400a814b00f601cc28e850901a72bcc3088b6e80f7034c00a801d029601cc28e815700162d92039c07b01a6007400984c10b5a1eec38e807280f73a1c03d40df8aa6249203dc0d3002a00740a5807b0a3a148c0ab800b16c101ee00e814b01a6004c1f0807b0b02068c26083b10fe237dc11080a51ce608040688f9281a701ec00a801d02962a1400a801d029602be6c98b6e80f7005400e814b125101ce1d885810fe23a741108e6b02520d4c6d68e5c802b13047a2858b003a01cc36285670a9a0e9403d851d0a4e1974284800b002a02bc2d587b91af61b1c3459091033a29a2057d17914d900562608f45003a01ec28e850900e6162c057856722f2005442540af89823d1400e807b0a3a142432e80730ace047c1d8858b002602bc0f98864815f0cb42b38dab0b1645e40b2407b80e60e9400e854d0ace047c260858b0b521b243db87b91afe35ec36386930d1e01ec057865d00160984066c58b0b521edc6bf8d8507aa3e647ea90b11eba3cdc10780d302da17f431782aa815f01ec009801d098201cc1d286c90c6e03342c5885522f22bfa03dc073074a004c00e84c10d9218dc066854d023e162c2b385a90f6e0ec400e801300f60f547cc8a5f0cba07cc5e3407b802645e40ff8b1a80e701cc00e84c100f6147432e800b1e8a142408f80df0a4e068c0858765151629cc1ac82e7015e0e843fd81a08217364c5c78b17048e2eea06fc07300f6047c260801d0a3a19740058f450a12149c28981a30026037c3b28aa914e62a8420890a12122195c094868b108a29941b1806b04321d643af87611afe1c543eb871f1b9e3ed433881b70d5e029431b816b1f1637c206fc3b11b263df40f98b1717762b3c3ac90a1212204a4118407b80f6047c2d687b71afe130400e80df001609842d687b71b0a364c3358b8e81bf13047a2801d02ae21545ce801d0982068c2d1824480f7004c03984c103de16b43db83b101be07cc5548013003a13041d8811f0b5a1edc0f9807b03de3d140a58041021629942d6858b0026168c1b688a705aa0a9406881af10f507fe0f78a7283e735fc6c285811faa42c47ae8f3701a205ac32986af214e0b8c430818f03e5037e0098073003a13040f7811f1e8a055c2008aa90026007426085ad0f6e35fc0f78f4502ae068c0a58d5b0802010461780df14ca042e2d687bb0e3a00746c383f9037d01ce08f810b0982007428e865d0016148c0d180732231042e08f84c1021600740d185810fe2052c1d882211ce61fa40688df7014a3e4a085c1ff021616b43db8d7f04c302bc545410b823e098403d81ff023e130400e814b0b460b4c55185ad0b16004c09a810b14ca0b563dd871d0f6e35fc1b682db048205ac784827e84c3098400e42d380821b6a130c5a3034622b20ffc11f07aa3e64260801d0b5a1edc6c2866b002607fc7be8b8e83ff2f1c2c5810b159d05962c5801316222be40858f7d1559047e260801d023e147432e800b1e8a059428e85090346004c49d88f9122624fc28890a121223ccc6ab81290d161ffc0b7875b126208647be890482cb130400e811f1e8a068c459411f823e13047a2801d0026059400581ef02ae2154498416589823d140b288f883434284870909082cb13047a281ff0b59047e26083b11e8a004c1ec801d0b02052c0d181a100161fc46fb822102ca39cc06487e9023e0e5c16a81a30b4615042888ce6834313047a281a11285091e84890a107420d64173866b0d16437a122c3b10b021fc465f901f1c6222720f7c3b11ac500763868e870039051e2a98992803b07bc00e82d31366002c6eb401d80260f7400e858305a613040f787f1001637dc7dd80a5016e25c472e8201028e03448918f9283df0074169824683bf380c16440df8b16004c7be82db06da090413f828101be015c65f8461011505e61b690b48237098454541099ffe233200ec01d05d63d1400489b30afa274200ecf7505d5004e0f781050212004c5a3801d0a121c6a00ec11b003a004c0bc810903bd07be009891f0236004c0bc8109168e07bc5a68a171f6615a432b917b166507be00e887d03de2842084c1790236007417c84c103463d1412283b11cd616046fa80c90016004c76e8fa501a20c0c0ab851d014a04240358845156d0c0e2608f45060505e618281790617001c0048508860b004c4c684c1000e0ebc27280131d263b72181c013123d0ba632b8b3682f3004c4c640178a3a011428485270346116c5248a83179d004e00b80131a36) (ReplayFast.packedGroup 6 0x1b040b685690c9e43546f79173014a05443908d7f036a0bb2047c211098101ee28e80f080df00244b3809d0baa268200ec08f0ad2162c2d487b90e463ef43db83a300f601bc00e8009002602541e782e71c721da4329828b0d86038204ac9670baa375a047c07b00de007400a80130196023c5f28a550baa0302047c9d90baa28bc4ce8e6c80f70074082807b0b1a004c16185690746023c17a85a9026e04ac3db87b9012a0942037c70d003a15fc00982c3020a162c0378569074616a43db87b90e4605448179157026e04ac04a80a51f7a028c00485a301c2027407985d5097212644e08db1022e156c2a184bb12e102566bf8d8507aa3f548588f5d1e6e083c04a406f80de1c32062c0c51bdd032e00480150026253404e85d512b901ee00a886f149101be00e801500260584037807b0766032c09e80c10baa12645028db1017a3984520829b1de6094c4f9413d80de01ec1d986470026162c61883d507ba36146bf8e1b0da6172c1ca82990d5e092431986971b8d032e009801d00de15fc0518009002a168c27280cb01e612e424c8db10ab6150c0ec8ec512e1032e00e801302c201bc03d80c1002a004c7be8a091de643a44fb406f80de004c00e8009002a168c0b18165019603042ea8385019b150463140cb8196004c00e83b302ca0054004816300de15fc0b08f7d1e92033409e8565140643a44f8413d87aa002400985a31fc20ab40ae86af02d612642a2905c819b28141c28c6b13e5032e0b2806f0b16007400a8013019a462c51d83c90195033603780cd003a002400a8abb033a276a066c58b002a0f545288a3d1b160c22065c015149a08b451d40c1802a279203dc06f002a07242d6406f803a007e004814a803b032c00e80cd0b16007c2b485a90f721c8c7de806f00f606dc0d688d080f7162c2b485a90f6e35fc46989a71f463bec284898480df162c2b485a90f721c8c7de87c30ef21edc6bf8015027a01bc180881105821d5c284406f936a269c1aa8810803f01bc065801d0182162c0cb85670b521ee41d28d7b0d8e1a2c02290910d1e1a4c3dd871d0f7a1c54364801300f60f6406684b1002a239c5198961003e290c1ac913d02d642943ea40c1819600740cb85670b1616a43db8d7f002a03020cbc01514b501ee2c580cd002a17dc0cb85670b521f0c3bc8a3d002a01ec8234197802a258c1378a3e819b004c2d18007061603342b48feb0f721c8c0a880a505720c2c0668feb0f6e35fc77d87b9032e0c044088b86832f0c2c0668feb0f6e35fc77d8b9c819b0c2c2c38015019a0c2c00a819e819b159c2d487b71afe030677d8a32803b032c060801d032e03320dbc0130a120ebc4548fea832f0e8c2b48013032e162c36485a90c6e1ee43918fbd02a202944688def035b3e8c4c141978ad2162c2d487b90e463ef44e840cd832e159c060801d0b1616a400a8961074a1b2431b87b71b0a06b43c68a08803f162c2d487b71b0a005400f80cd13c906b600a80130a1202e400f4197802a032c52d40e5875e0894759401d803a030600980cb0b16030407285690b521ee43918fbd032e0f2440882b3008e38e41a9835f0d5e194c7bf8978832f15a42c585a90f721c8c7de89b28183032c072830b1fd61f0c3bc8569002603041e488110566011c71c83e706a61abc3298f7f15bd0306072806f019615a41858feb0f721c8c8ab812902a202943e187791af6004c00382910286162c00a85f707ba065c3648d990c6e1a2c34990af012e105406088a1210220d20cbc0cb1771039606580150216205c52d40cb8b1603942608197035a15a42d487b90e463ef40a880a511a23e8c4c180cb002506b600a81ad186206be1e7858b1afe1b5432b8a48835b005451941978026001c18581970ad23fac3dc872302a202940654197800e0224360816d861600544ce8cc8827b232c3e288c881cb162c07284c1027a15a42d487b90e463ef4468858b1f46047c4c1413d80de130408f83b30af6004c85d8f49002a16b43dc8723141243a40f140e58026001c8c484c08197193c6f7406f802a004c037912d01ca162c2d487b70f721f0c6bf87230ef2032c1d1813d1f7a05448178efb014a267c0dd80070d920c0431b85d11bde2e12072c01500de44b4009858b0b521ee43e187230ef2032c1d18fbd02a2455c81780a501ca092c5be86c90602402c31b85d1130237bc6c140e5802a01bc896858b0b521ee439180cb205e0e8c0098007003a03941e4824d1c72011c1af865321a22b5a072c01500de44b42c585a90f721c8c0658fbd0599032e00a8a5100de00545fc8a5a81730f7414883af1bde0e5c06580b905e222840cb802080f70d844aa406f8b1601bc03d813d0a120054072856522c228b41e785ad0f6e35fc792877c81cb0054037807b0616162c09e85090b521edc6bf814b01ca23945168f430ef9039600a806f00f60c2c0b1813518b501ee272801501c901be2c5801500f60c2c284813d00de0f8c1e4819d0dd215948b08fb315763e643be413d8a120c2c00a85690b521ee43918fbd22ae40bc5be8fa3130101be03d830b002a04f42b28d6922c2256c2d687b70f7635fc38e806e827b01ec2c585a90f6e1eec6bf871d02da04f40d6806f802a2944284858b002a004c09a81bf02b628244fb8f7d05b6065403741ad8616052a09ec58b0b52)) (q (ReplayFast.packedGroup 6 0x41400b801300f6350c36487b70f7218fc31e86391afe1c8c6bd804703ca3bc46cc880f025e194c27c86d110da1acc3588000801300742b480070012005c00f4027802e2e0400980070062013c6d8816b0baa00fc079801d0ad2002400b8161076639841a98af3074e009c6aa87b90f761c8c38e81e7014a045c24c80691ca206f2027c01d0ad2005c0278c3716cd013e018801d0ad2001c00b8013009e462c5b786570aa645ec5a9404f807e00742b48017009e1474037c9c916c5013e00e858b0026001c0b080470ad2005c2d487c30ef225445b24047803a15a400b8c9315d500fe01880070012005c00980f10baa2652018c031002e2a12018c01d0ad23ffc013c01716dd007e0a38990802b0cfc5684007800e00540478089002e40245794007802a023c03780070a1200fc0db40158b1601bc003808f0ace1b1400b8015002623744fd89530a123f8c2d5851d17ca275c3de8a1b0e2a01ca003c08f0ace009c00b80070b16026c1d58031009e011c284803f0b521b243dc86370e4635ec6ce8ef11b3204a4052868b215e104467940078136023c04a83ab0616161c0038567004e005c00986751c0a16ac31b863d0f6e1ee43de8d7f0e4635ec3c48efb1b3a3bc46cc801f025202943458143202e42bc5ae8409082a146c11f80971572343c5404095811e025404dc08f002e00542be8a1c811f005c009801d0ad21304037858b011e24ac4cd8f9d0b562bd43de85091fc61c5428e8be5150e2d6c0728b710f06086c06886af0b7e35e455f408f8b16007400b8089176a13041d9858b00de00742b480170026142414f864f0212311c6e185a91fc202947324089802e24a2037c01709820c2c0038089075e3a4c6ba404f8b163e72023c67515d500c62b4801701be248a013c0170026162c01386c50ace023c04d806f008e013c0188aee8137023c01385670b16005c00a85a90f721c8c6ce809b036e001c5be8fa315de09944bd409b804e023c2b3858b0b521ee46bd8d990d8a19d454d4095802e031c491408f804e159c362858b002e00540098a2111ba27ec28485ab0a2a1edc3de8d7f0e2a03bc40b8a1d075e3f8c4eb8e9312a601ce07287830806034432985bf10460ad44f540278b16005c00e802700de249c7ce8aef1dd61422037c0170a461454185850905123e744bd40478cea2d82013c01d0ad2162c00b80130b521edc3dc8d7f0e461e6c01384c100e601bc2848be5008d01be2b4858b0b521ee439187b71afe005c0478fa315de01bc576408f920e0fdc493407396f22dc4037c5c70619011e6de829f0d1605ec5ab4027804e00742b4858b0b521edc6bf801713360a247ce867512f626442848efb023e263a013c01d0ad2162c2d487b71afe005c0098007061602241488efb09820f641d780b1004e3a4c8b990d516b5009e543807314fd007e33a8b52803b005c00a8a26802f007400b801f004e011c2c585130af215a40f484a5011d011e023801f0b160c42023c0170012007c01390c51389009e00f8017004e007414985690012004c2c584991372146c4e685ab0f6e26fc6bf8fff1e8625b48c5806e803f005c00e80150332007a01fc51b0a3a15a42c58513002600fc0238675006226a2023c5790ad21044059403f89ca15a42c580130b4619d439c80319c8616aa00bc027003a144c00b80470ad2162c0188509008a032c2bc84a5007e023e59e914a806315a428984e50a3a448c72889d10af200c415e4047802a02742c58509141245e452d4017802e009c00e80150026001c1858089075e146c23d8047011e02546ec87b9054d02565e1809b0e4235fc77d8e931739023e1858007075e005416f4047802a0c2c0038a5b01aa0ebc3db8d7f1df63a4c5194017804e00742898015008e023c2b480950af2028c2848045094a00fc59e87b91172005c4de40a38a3a040c3b74095800e022404780470616161c2b48027003a19d42a485ab1bf6026a047c10b004e005423d80fa808f00740478047222622cc89188a301121e02023c01d011e009c003830b011214542e28bd70792011c158408f802a097c0f8830a804f023c2b48027042a3ef2013c01d004e023c2b4801302c2002404a85d51ab2028c24c87650ad2041405540a381760b2204ac027001205a400e408f8982009c00981610012007400a825f013a282452a85d5011e149c4f28a4914863ccc32b90a121221ffc6ab81290d161d6c0b7821914663df44fb408f802a074c013c08f0982004c1ec801d012a028c2b4858b0212142406582f30b16142406084a50afe15a42898013004e167c2b0846908d616ac3dc872322ae04a42fd84dd082a1a5c0ac88a10326210c3098f1e804f162c284856901c2009c3b28dab1f3a25fa013c50908623e7401341098a3a38d47ef89a48147005412f809d0a12295450483a112c2149c5218a3305ce0d640d787590341027628e8960812b023c26083b3003a144c2c580950a1202742bf80c10196191c25280a30ad2162c179856901c2162c7ce81de81c3042446040cb802a116a060c9471f3a454a04ec095011e13041d9801d0a26005412f857b0c8e2954252809d014706542cf85611d2a11a435d8316813b005447380298052279204ac58b011e130400e80150026139428e84cb12c23e7414f8982811f023c00e830b0982004c00382910112) (ReplayFast.packedGroup 6 0x3cc2c280d10f2e007201ecd5b02561fa41ed82050aaa37d410f803d1e8a055c0018c8b0762363445090bb2132047c178814505a20d4474585410db6224c0918a9f104104ae0c581911e1504a664580888247341402f411f87b60ec408f820502460e5a08fc3db076215543d487f0822f071c377410b88b200ec20b410983660392081c43f0a561dea07dcce309d23372000c001149d03e60008cb681e700045a240f180020782077c0011a0d03a600087da81cb000429640e18002247206fc0010a51035600089c281a700045ec40cb8002265a064c00116e9031e000895e818b00044e740c18002244205dc00114e102d60008b148167000455a40b180022892055c0011799028e1d382fe813b0f542cc84050ffe1cb479b81f90d5e35f204dd0750e7d025e2bb8da1003d02562c786d71002200c37d86fd03fa13c2049c00101f1023e2c784a10a2e106c279401b803645cc00086f3000243b2044c00114c501ee0008a5880cf000458f908315c9018600081e10dbd007e00f86dc80830f1c1f587710ee636146bd905f051a2f3a00fc6e3003e01ec7a083bf1bd615dc00181570b3611c42b084ab0bea14d46f08d5c803f000c0ab86e30b3615dc6f584710ac212ac7a083bf003e010440d86ab00c1007e00181570dc614d40c1801f03b501063718deb077e0104030c47f1a1901063718f41077e37ac2bb800302ae166c2388561095617d47d885bb00823dcc00181571bd604fc29a86611aba0324267806100ce0b74047404181261b8c7a08fb10006055c29a859b0aee3dcc04481c3077e37ac6ad84710ac212ac2fa813f008202541bd883305ed025600181570a6a0dc46ae80c9099e019c54f89048127125c371408f85ae30e2044c6e30006055c29a82ee80f7000c0ab8f73039a070440d807b050e378c742407b810e0a52039c5990e1501be0008bc0808f32e46568c81198237840748cc6802700045cd400380063de401840038026000c0238c8b150a356c36c8b8107aa2bcc31f8de916dd011e6ad80470006034a023c00316c9001e2ce88488007004c001806f19160ec476f8f671dfa04a436c807b000e011c03987cb15160714551407380de3b7c00183b100263d9c03d8c8b0db2001c77e8129008e3b9c05283d51ab601cc0448b930c7e1d2a044c40d0fea1d3431f82a8808f0e94562804715a9001e5548adf000e2e7203dcf6500dd01ce58d840d0fda35fc7928b1680df01cc0378013011201ec16c8b9c80f7000c378807b05b22a2a03dcdeb014a0f241cc859300f6399c498408980de004c00182c3034e2ee45c389390de23d0417385911df62a4c5d7833906762004402817709420d5c37d873303ee13dc27a80db0a2e107a03dc19b20da2e3a037c06f00e71b1436e406f80f60e640098f13000613940448aa91bd601bc0208073011d01be789839900de023e532835f088e2a82044c07b01120f1c1cc800307d61dc483181b5039e32fa044cf730db901ee5dc8deb1ab62c24020807321d22b1a039c00309ca42541b880c900ee08a411581eb050901be1ee90d10f0e02d2023c6950ad6011a02fc00115b9013e0008b22807f00045534003800600fc7bc8b29007e3de4001804f1ab62bcc7d38b6e809f00fc7bc80031251011e73886c6807f000c0138031800203e44a4402780022dfa001c013004e000c64586dc804f000c78984e50d82167417c8f731e8237ac7dd813f1ab6125c06480b70082120c0bf821300be018402a801f065e09fc3158c1d1711007e6f58f73027e03247dd859d016e084c02a805f1ab6010424b8f4119163c4c1bd8283050e11fc0c040138002139400f86e28007009c0188a7d00062a8c7098a731f4e2a82001c0270b22000c00983c9081a1fb46bf89bb0da900c647c80278062004c1e4800309ca164c01f80470a723e0c052804f1dba35b43578026809f03647b74047904a2d2c20687ed1b0a417c5a3403f8026247c01f8e131226109449f403f80061b140a689428063000455380010006004c1d28593129238345a740279f060fbc0a78143019206140ea805903d9007e7b28a62803b00045a74013803a29f400e80131ab6000c1d28ae70c7e35dc5a3401d803e009c76f80030b22007455140279526007e5f580138006004c47988ef1dbe23dc2c8801d9ba23cc2009c91f000624e476f8d5b1286244c2b58a228007000c0098b508007000c1cc8591105d004e11b8003003a004c7b9813f077e3b9417c82d91516420c4038779012629946ad804105c20322009c01f0b260efc77280a5078a0e6479887ff100e1de43f780131ab6244a00fc0d9209900760008003154e0e642c98e0d0029000e001801d0db22d44001801d0db22aa400e80030db2356c2c8894b01b236bc592401d80022d3c0008d5b154e00042c8801501b236bc591401780022f5200ac0011291004e3a482fa800703fc2e1800318a629dc47985c3122e24d40a48f52801f00045db400980022f72003c3570b81000e32c82e88003000400784fb0025000600980070062000400a85d5004e005c0048002802b00546d84009803a009c1d58017000e00c4009800100f61b2431b863f018a2bca000c01d004e00c40038013000200248c580c7003a15a400b8b5f04e22d4a004c01d0ad2005c0374001803a162c01383ab0012351c0188569000e)))) (q (q (ReplayFast.packedGroup 6 0x4ec63240758db20dd41b781c703a2072c03a86a901122e4c09d869518f902260e581d1038e01d41d1837506de0d4c1e782e7205a02141f883f30d0e0a2c3b688071e862f1a042c1d1038e166c0d0850a80fb07440e3800f0036017c36c859b06ea072c77e836f06a62af44fb8ac515be0b9c03e902d1dea3a5456a407d8b363c7c8168ad480bf006c0e381d10fb2225c03e887700bd01f600d81d1112e1f6431581c70272003c24d815a80bf067c56d401b801e071c042807d0fca006c02f905480fb02147e6807d001e071c0e881cb024e319467180af00ea2a9400b8089069e3322057c127154612dc25a8ceb0bbe335a047c6e910ee05a43d3407d810a18ac03e80d308ee021401d800f06a645fc23c80c1010a074404780d3038e1f64374887708f200ec8bf847706a6104c06d8277015d036e26280db06d61b02057c2bb015d036e1a98ea3015e36f436e40d381a6021431540d3811e02140e887d900c1023e042862b001e166c0e88353011e00ec23b807d08f23aec8bf849f018346040a180af908239545568aab00e623ea047c07d010a074431580611c32016c75684e503ea0d4c6dd9125011e05ec0604061815e0182065c19f120903061628e5501b623f2057c0af031a066c66940af99b605f466a408999c613ac6434085892e003a03ec49b001d01d62cd80891e3d01866908d2d02e634d202fc1c7001e006c2ce820507c240943f2401b82261f9200bc0fb190d003e00d8015002e0dbc007805f06d6009c03483c907ce1dc43ba8d850e2a04340688fad007e417c055401b802e0dbc0304017834e005400b83750036021402f862b01d23adc0608cf6802f069c00a81af06f6005c0e380cb010a004c01f807501a605dc0bd80f7015501d60a085a0802f071c03a807d010a0744076894512e602bc3fe80d3002e065c65f41af80be01a400e901d0025069e0d3837500363adc0d6c05f018232820d3c09306f5068677a887480df1104037419f8c3601ba0cec44300dd066e21f806e8333147c03741978a2e01ba0cac43d00dd063e21d806e831b10e40374181886e01ba0bec43500dd05ce219806e828f111403740198a66006209cc1470271059622a818c818f400c0634111822239fa0aec105012d042e2f5810a822f045c8a140898ae2166c2ec84a51ace184c26d8e1f000a02220acc4950a9e1242032c52500dd006625280651d2a05f400c4147828e326c2778d4e82970a441d783d9072d050e8c082ba827332646a484eb1a99036e06d827314b9036e06c80db156501b6036806e818726f477380c31ab6002c4c1896b11a2036c2a386d913a104ce25b8ce2825b368c65d41298cb2050a091c6d901e1045e0b28575006103e62fc846d0fbd03de648806e81eb106c03740ef9e1a251a06ec013018a0d6401340d581f20312065cef902550326267806e818f37d400f406f9aba01ba058c519026606e418640018002031c065813b01a9000600080c90161022633487b108d2134a00dc08901ba0a4400d825706f90226044803f01de0072044cffd011103be40f80aa8037017c095801b002903760958030815f262c25681168113459404440a79ffa0222047c1a3187630fc61e8c410396040c61a4041808203dc4948129015e1c02020c0ef1536023c380804101b9023e54d8b8116ee15ac047899901ea356c579812316b23ecc0538dda81eb2664513816301e904a604789990016289c5c083ab16ee0c343908d7f014e376c7d98b591e862dba053c08f014d037624d8a30814f2e044cc8b770a3212840b98b5901de1b741eb80a70e02002c657849b144e05ac49483ab20123d2c57983531b99029e5c0899916ee14640b88b6f0b22128479981590ffe200470786fb08cd023e077859d16ee2e0405383e1101238241028b6f1bb603440b5849716d6195c04740a781de2ddc5c08b29014e40047fe8caf01a2376c0b5849716d604a45b740a7814e289c445801e814f2e0454d839f01de3c4c5ac83cb16ee1a44346856b025e24a40a58e2919d204b409c87710ee618e43a7872303ce2dbc053865b01ba083416540f7893603ba020cb81073e010207acb771536191439487f90e461dcc3908d8502660e745c090071c5236a4111907b02ba2ca4579863716b20f7424682412182063c6ed914f150a03d407b881d0301063e0c788a1128a2dbc380905f1251064e29a81d48323024c013418b9bda19fa0c0c971068e008201ecbef007a316a0bfc1310152316c7578c2282f7183c215417584fa18aa08bc075022d05760ae8ade82db1ab452d41698b7a460a0b2c57501e105860998b7682bb2b5434a8abc82b33d3c799415187ba18a209ac131026a29420a7c9871271032609980c8820712d4081414d8c92190a0a5c39d1836447a0a3c4e709d232720a2c5750c95050e32b8b46827f17c43348a7a827b0e741e3848703f20d4c396885103b904de228842a812b1ad404a412f893604ae07886da8253196c04741238c7e0ea41e1835b1e5d047e1ce909c811f023c3d18df881c304c411d8d9c8183013c10e8026807b2a24806400b801600f2033c175018900f609483db02560814645803d01e6356c2c287e901a23d1403380c10f2e0382033cc8b02561fa406883db040a356c01e85551bea029408f80671b72200a08fc12b0fd20f6c102803d1916) (q (ReplayFast.packedGroup 6 0x642045c6d9020a002c051402b805602ea03acdf719e2088405b811d1ce600840c380028063128428c879c803f007c05486e307ae1f7200fc0310312166c29a85b30936007c03383131fb23c7c438803700ea157c07180c708f20264030401f893616cc29a818903b60b1c1b5836f0c56007c055808b0a6a07542cd88710192157c5df80e2811714d40c481d503b60dac1b7849b003e02ac88485b30b36387c35d8f8b01c62efc04540ab8b3600c4252882708da0a3a04cc62b06e2001404c40a986de1b8a04cc03504c6188a04bc0ab1b2600fa033c371001d00d631580051bc500c606b80350db200c40334035806a1b72033c0d70a6a06243548a0720de135c03340358152035c04b853503121b2c36680af0172014404c80351f6210ac4384051807604fa01ac4ad0152035c29a809920b200d40b38fd906e2014205cc0d70a6a06240ea82c7140e18ac26b91091f62387c06440af81ae166c2ba8189094a176434c869f0d76175c23485608153126c06b409981ae14d40c48067140d022e65f8bef00de32ea03ac1890a6a0dac189850f0d72222403a8edb0db901d60a6811680cf062429a888906d60c4c39f8060809f065c4a140318a5e166c0c4836f22de3a540ed8613026d00763608074802b015c027400180ce04ac01886e300021b6c1d9857b002a3d240d6401581161b6c00a80010d9e0a4400e408b858603cc83840158256005471e86e3001601ec054847f1845019e44086e280031b8c1ef81a5025600c4005816300023ecc03380cc80eb03bc664405d9d6a007a029c0af00f5001e03f8006809f15c4045840b0a5e180a004c62b0c4600160298009009e244c2f385ed000a014c0048015009e036c4278912809f026402980090c42017402782750c7e0a7400a85e70bd2252c49f881b0db2044407380e9123e09ac03a409980ba17b441d800900a6174c4894009809e04542e9805d0b92048c24d800880bb18842f385eb00a6013c2dc842b00aa16d46918d2f02e634da02ac12b0029013e2f585e70c42015470c80b90bda017402980150bce45ac0788009809e18fc004405d8b6a188402a8e1902250156002862101f5014e02a8621020a12742f585b90b6a014c13a842b196a32cc0b98cb080a716d40298cb517da01bc65840538b6a386402940558c42017407685e70bd6041424e8573013208d42f4812700aa039c07e41278b720cac082849d0b6a044e2f5805380a62fdc6e281078302336a029c05300de063c66940ed8c42041424e85b50bd616e408380ed187a2f840378c3e81db10ac07641078bd2179c3108105093a03a416b805d046a039a050c331199101763108105093a16d411a80050bd6179c2f480dd00ba03a42f385eb020a1884002823501ba017400285ed0bd618842dc827f08560b5c076405d8ae6017404cc0a10132121207dc5b904a900ce019840e81ef344c68a81731a2d03b66268c4902e6312a074d0011cf2343436e40e78f8e1b74686838b1b7d03761ec83f50f8e36fa06dc1450db9001606d827d0bda18840028cbe81b716d431080d78256127206ac5b500c1034e1198bc881833b8c06440b997f633640c08cde801b1b046648a9f001a2b6a05ac065128502a6054804e815f04c40c840a3802a37ac052803f07aa41b4055401381ba04c400982e7015e0e8c390875901460c1c78a804e815f35fc7a180aa813f031404f86d9025e011204fc9bd013e125c062409f8b1e03d404f80af01aa25ac6c9849b11a102be00580d50db2400406889d112c2151c32b898302b21e4437e8d7b10063f4c6e78f310c6e035c05c898c813f03d477188371a55026e1ec8291075e39bc20190b321ee370c15b831504d9025623684d4811332fc2738cbc80e3066c5f9405397ea05cc5f94051801e00d482740499b920eb41c883230642055404d402b9b2602d2001c00302ad00961bb800e80470184021809e801b1ad4562400580a6457402980951942012430486230046182470f8005226e300c2f280331c3230047108be90bd2303c2598025001a0144608400d89660cdc300800d0fc237fc20740259816174c5ef82a31635008e3048e1f000a44dc70c8e2109ca3b3c0378d23191e312468180250356096c0288c2d00561c1c011405188e211f427f4025804a348c6478d031a52178412d83370c0201443a087431c461eb4105800d0d6e0be469386771d31012602986091c3e012470c8e211d9e02545f7806f018243ac2ec807108f2323c6248d03015e34a2038c5d90962139415d8089009e328401282a3188a34246768c95020e096c0d580710e0a0142044cc29185630cc60f8051035602243a140c180a61124252916d0bd2378a057c337015600fc00980e702a2007204ac74500a732f40c78173180611dc65e818f1942302c0c78173180611e45ef85eb036230342ff8de30c4618ac608860b04ae139c600802b00a61cdc3338785084208f2044c7a501bd02162cd87de80fb021c007405d81fe03f402e8cae80eb1654446405f832e03d404a401b80ca2eba007c00f092e006c007862b00be01f40cf86d906ea072c0e881c7015e01d4354804119d501d60e881c70db20dd40e580af1dfa32bc1b78089074a01d44f28a5114660f5420682e7010a1fb41f883f315861a1a044c08914b502be2b88d67094a211c2ec408997ae) (ReplayFast.packedGroup 6 0x18201bc019001a00fc3ec812f02b6170c01b83db017a04a46a08d3909ce34c201bc5c3025203fc01b4043801a003c75980218b860122006c0570042013403780190086090c751800c808700fc029402180f601341b781dd1eca3bbc02181db023a059c263818501e60082029c06f003210b401e404d80de014c00c804d007e369a026c01900de014c21785c3034604a469f8c0d1a160134692406f80560de401f80090f8e182c06e804982523312015c03f0c55006600c803f0c56012400c803f0c560de405380ef01e2002430584ad00de04bc003802b04fe3f1c0ee40499d82012200cc0230031003e1bc800e8033029c01f80630032029c0ea8075015e00fc23685610a0200f200cc019014e02bc1b78375012e070c03f8e95055e39f404a80c480ff00641f980a7015e00fc1ba806300ea010c23c846d0902038a00cc057014e076c0c381dd023a02bc785803f00fe054c00c407f82ce010c031405786ea421c024c12f025201fc2e180b7006f09ac6214025807e0092019ccbf18b633040848cba804b00dc0248415015204bc0aa80a3006600940eb803b00ae01ec23684790ac2134c254832500421f4404086dc810f32f40c68cc081033b0403fcdd501fd00de0248477215500ce0aa80a903aa00dc024841500f601fc00cc033003101fe771803c806f00dc1bb862a806f01240aa80a91b2e00ec13d8327098a00da024c1550152137c351807f004a0204315827b00921b72040c07f02aa02a487287d901a901fe054815521ca07740ea83770c560302017c0ab005d01c625280f100e101e600188e6807704bc0ee803b209d015602a890080ef080c10283e1204901c601f80ab00c5011e25280ab014602bc25d849f011900462148427002212ba01ec03d008d01be25280f0807b01bc0c7803c80df30140c68c0880d3182400440479a6a011c603406380e2348469a806f1811011e0ca8cda805f02bc05186028047001420c80a700ea00fc00384a5097603a401980c8800f001c00f80050832029c0118175107203bc01a81c1199203dc096802f1959008e00380050832008a003c01f000a106401d8417000e0abc85c40078076001c20b801f055d00ce05786bd0a0603ca003c03b0cd217e4085801f000a1064053812f00d2143c0e08183064e011c0038c65026633aa003c18d045e24a45428b6f0b2e2d62002c0af025e001c03f8087000a00cc028847701f211e420b85b90856036c433891300b329cc6c98b1680a3129401bc46d019900ce0038005010e029c7fe8fa91d420e2c25280510db9001600280070066029c097803700b2021c03b8ead003e01fc031877f00f1018e034812d008f2a8c5c989430b2e2f1a01bc08700ee3ab403f80a7025e072c0e08063095a008402380bb1c320a0401b80ff04d604a462c8c570336315203cc1291a7e34940cd8d38808f01fc05780630abe01642ab80a7025e017407181c10396021c70c8281063e011a031c1c1010e02bc053850c80b3021c05380af094a381c0e084c8806f0a5c7608eb300c63db2019c005000e021c011c0a700c100160038005010e188c3048cd3000e021c00286230c1200d406480a701de070413a827d003e008c695402f86622e4a011ccc918c232cc6668331096a2e4a003c00700b2029c02b805b00f2007c07d8060800f016400780a7034602e40408037000e008c63b8c7518f231740cd8c7a804713940118ccb0206333a011c62b19a1001e053800f017200dc0eb8081003e00e402c84e50346008c271850718ba00cc07e80a1000e0974764873b0f4a338c25a80de800f0bf40818267005e1cec3b38cb5000e3322050c0fd19ae33541b980a1196103f66328c630336317a019c03318da31c40cd8c6e8067329465581031951008e01c8ca7006e318405380590102007c011883919a617946598cdb04b212d4764873d1c4a00ca011c00f0102029c01140b9825e00fc0464059815e029c0978059093e3aea02cc0b9025e03f46538059025e03f40078ccc80b3042c09780fd19ba029c097803b001e0404133812f01fa070422b8ebb003e01646418ecb1965040622b904e81fb00ec02d844b011903ee2878607015e0bda079c0751b8103c60578009006a08e2077c009006a3a12003c33106cd00060038000802b005400040ed8326000206ac0d5000103a68b7800081cf21c40004085810a0002061c0c30001036e0a18000813b027400040d982ba000206bc6f10001033620e800081931f3400040c79c120002062c827000102f676b8000817732bc00040b9a302000205bd001000102ce7898000815f166c00040ab8a5e0002054c5390001029e29a8000814715c400040998a7a000204bc6d90001024e2da800080f716c400040758ae60002038c0711a3e06746034071828e01c2035c16d008101561b2893480a7118c064403f892e00060008054807b051c696400180020314371803d07ae069201ec6e3014e025a015c3b11dbe01d2013c06d021d004e19e8da48003004c01f86e30002002c0c882f901321b6a009c6e3002607d401380a30db60ecc05e802b1c7a014c04981a3020a316c01e816300d61b3c14880b28057024c0c8807b034604140bf802a814707d408282c301b2170c0798100804f1b8c04586da8027024c0d186e30db6009c045801300f502660d1807b0026))) (q (q (ReplayFast.packedGroup 6 0x5c09a8c6900d60e8c009830d218a1c845e78c4f1739004e5eb8bc700262e4a00bc6a90002058c5138b8116b201042b7803c801f0f6c04b8011001635cc00789f715be2b3c5628ad507560d0a008c09707b602ec005800112c22744026803f1f6601444e290c5133235cc0078976800f000c42f800d000e356c1d88011003a005c539401d800e00446fb8d5b00322c5c31f847f198500666c98002802f18fc80f8cc28023005c00140078006001c0088017979e364c5544011800600a4001900900b1001e001885f001a000c0038bcf14922a841678beb168d001e0018d9313ca2aa400380d105ae3acc05f800f14c9001e61c8003025e0ebc72d80ff1d66052c6ec809b0e26377c2df90fd019d00160cc821701ea024c66d400380320f8c36e803f006a0064001801101a201ec0978005000e000c101820707be014400e4011825e0f241f180390e6a1ba42328084800f04bc00180b301d60072002c12f127e00641f180430006009409788f9025e006400289290c2220540154005803204bc4d188070ef20f9c40287330b2a015c482861103f61f1448980d1091a24c2001c02d1ab6000c00b8007025e00c400288bf11c600cc4c44005825e16640498019073a001449e88cd0ada008c019813c800b006432b898916e605ac1a98005002100c6097801911ea432c46a402d803204bc01b402b825e244a003c12f000e00dc00c4007825e001c00c83c91ab600ac32b8595023e239a003c12f002e000c01f8a79025e00641f1835b06c20d94049802d0e8e23ac02a800703522622016c12f11e2248486988fe805704bc49e865111c5005e00b802590be006200bc12f00f6000c7d9803f002e00641f1814f005600c406b802d02d60092018c12f002e024c01f802b0292170c673402b825e02d200bc12f00f6000c049801907c600fc36e80171f52008c0c1838b00ee03bc09f8062802304bc00c8d651199000e09780350032000c00888f91346201c3bc8f04802304bc4a3800300f200aa001c12f128e024c00c803f00060f240a485c30b221b5440186fd002224f40cb8d38802301ec09789470b22024c03a80f5091e11942b08011009e352a001c03f000601ec09783e1042e251c00c8591005a031c0b580d1007224f40188197094202cc5f8892c807303d44d1865710061bf40ac4031825e00641ce8093119a24f40cc8031020e02c2001c12f007e251c01c80b30006237c47188e50cae014a01cc07b025e00b40b5803f00320f8c4a3803901ae1b7201cc12f0b2222fc47188e5033203d44d184a1225d00de49f8611122500ae09788d1007223e200cc12f005624e4049807b025e0004468803f012e14444a58037128e3ecc47c8d81007601944a1802f00e2006404e88e6807704bc01b89471f6623e401f80d102ca00ec0b580ef02f2032c671403b825e00dc4a38fb3007500de097893f0b2a144401f800111a2066407a803711f205c4799880110061bec37e89ec806f04bc01f893f01ea0004468819909ca14441eb82171a96170c6ef860d001e35e4482402b825e24e4097800100b6234447c802b006d016e097800b11ce025c4a583ab12620004468801d007e02ec028893f0686250a028c07b025e0054055805100e1015e097815e80a70f3c02f404d8002027a002c0930009012600080c2808f000406c404387aa04bc1e488f2807b31a40c58160807724fc4c488f8807305c401bc989127d00d6097893e806705ac0044005800a076a015c12f126205bc47c4025825e24e44738e591285006623c84810e1e0edc04a8118802f04bc468400f807e3b4c0078093002e0062007c00f04ae04bc01f8090801f003c12b802a801f005c0078093003300fc01e4017807e38640348257003244ec02d8039002d00660348082800f02440238006802f04bc046400f8032005c0498035006600940498019002e00d40d1800f1a2d00d622b8093197e006401187d9010d00960e38004803304bc000801900461ba200cc45f09ca114c00c8017012600d4085803b004a09ec6508c5b197232f423b847905fa03d415d884115d900d60498cbf08be139422980371a3a139c01a8d28806f117c272845302e632f200fc0891991006603e8174802f0704002400f9a2634640728c728013002412b800f0132067c3158cc0801f002412b800503b60754007831904f23a8c01f8062801f00140ed800904ae003c00b80e70a1e1a140158345153d005e0048257000a005c7178a9e802f0024007825709c600fc00f400f800a002400086e9001e2a7c21787e3002e09a45f38bf509d22fda007c00904ae18ac227800904ae00040474009807e001400080090dd2029c0ed80ed015e01d402e80cf01de0ddc0318bbf08da1f7c0714009800a002404981da80131394067835306e2003c00e800907da01cc3b88d8501a5001601f8004801f000449c800d857e2a4a002c00d083200143ec400d812604bc000807b00ea008c374800f10ee035400681d700ce1b02007c12f004600043748093006a21da006c46d0ac20254090400982362a92000c09300320034097800f02b601ec01f87d9008600dc1ec908707ea0e3c1278001009200243e3860b1ed9012603a80611d0611b475d8561050209043608877024a02b2000c037001a0f6400783f5071e093c00c803f0fb204bc0008ebb0c56) (ReplayFast.packedGroup 3 0x360058005001a2a843088d5b14e50036001800b10be37ac05283c720da356c58b912b0eea1c5401f80268017000c002800d00060014045800700910016001812f000a002c0d18021018e03440498cbf007e01b40cc8065021a2fbc3748711005e35fc00d89a3178d002e097800b000a008406b83e10022202405e800f0dd100464d989bd21962582007c0c7012600fc025801e80171b74002c03f025e000c04b8011001e3bbc7d9804507b6002c0028199179e29245b780e120122b3c30f8b16801f004404b80bb0016000400a800f0025005603d8003025e00fc00a806d00a20114049819917ed004e00081630d52)) (q (ReplayFast.packedGroup 2 0x2e0048005000e00645d3800113790026097807b00160f8c004800d0032292478287710ee63614391914f0c8a1ba45e384a501563fea006c00b000a0032004c00b000a0024006caa121962792004c12f0016001400c8a49137a3c14004830f0ee1002e0018005008e002c42f8deb014a00344de90f112d5) (ReplayFast.packedGroup 0 0x2800900062a4c000896b012e001a001c0031b26002c0048097174d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25094 : (runProg 6 (evenMask 217) (s25094,get4 s25094 0) p25094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h63 h64 h80 h88 h102 h103 h104 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s25094 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z771 u77 77) u80 80),(R Z5094 u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6806 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2590 49)⟩,⟨⟨Z182,(R (R Z4504 u60 60) u124 124),Z182,Z182⟩,⟨(R Z1037 u88 88),Z5236,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u102 Z1967 102),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z351 u103 103),(R Z4791 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1323,Z5454,Z1323,Z1323⟩,⟨Z2230,(R (R Z7567 u24 24) u88 88),Z2230,Z2230⟩,Z3339⟩,⟨⟨Z544,Z4959,Z544,Z544⟩,⟨(R u29 Z1469 29),(R (R Z5650 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 (R u102 Z2364 102) 109),Z3639⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4052,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,Z5120,Z907,Z907⟩,⟨Z1791,(R (R Z6932 u16 16) u80 80),Z1791,Z1791⟩,Z2670⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1105,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1105,Z1105⟩,⟨(R u45 Z2084 45),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2990⟩,⟨⟨(R u65 Z441 65),Z4826,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R (R Z5496 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2253,(R (R Z7646 u24 24) u88 88),Z2253,Z2253⟩,Z3451⟩,⟨⟨Z564,Z4996,Z564,Z564⟩,⟨(R u29 Z1505 29),Z5711,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2433 u103 103) u127 127),Z3719⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4182,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z967,Z5151,Z967,Z967⟩,⟨Z1833,(R (R Z7076 u16 16) u80 80),Z1833,Z1833⟩,Z2752⟩,⟨⟨Z287,Z4734,Z287,Z287⟩,⟨(R Z1147 u88 88),Z5357,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2165,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z2165,Z2165⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z488,(R Z4881 u103 103),Z488,Z488⟩,⟨Z1391,(R Z5559 u103 103),Z1391,Z1391⟩,⟨(R Z2291 u124 124),(R (R Z7683 u24 24) u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3500⟩,⟨⟨Z593,Z5036,Z593,Z593⟩,⟨Z1553,(R (R Z5780 u60 60) u124 124),Z1553,Z1553⟩,(R u113 Z2510 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4360 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z998,(R Z5200 u103 103),Z998,Z998⟩,⟨Z1864,(R (R Z7193 u16 16) u80 80),Z1864,Z1864⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z315,Z4757,Z315,Z315⟩,⟨(R Z1199 u88 88),Z5420,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2187,(R (R Z7459 u16 16) u80 80),Z2187,Z2187⟩,(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩,⟨⟨Z507,(R (R Z4918 u60 60) u124 124),Z507,Z507⟩,⟨Z1425,Z5601,Z1425,Z1425⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3569⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5066,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2529 49),Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3946,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z776 u77 77),(R (R Z5099 u60 60) u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1712,(R (R Z6823 u24 24) u88 88),Z1712,Z1712⟩,(R u113 Z2604 113)⟩,⟨⟨Z188,(R (R Z4542 u60 60) u124 124),Z188,Z188⟩,⟨(R Z1041 u88 88),Z5253,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1990,(R (R Z7305 u16 16) u80 80),Z1990,Z1990⟩,(R Z2942 u125 125)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4801,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1332,(R (R Z5461 u60 60) u124 124),Z1332,Z1332⟩,⟨Z2236,(R (R Z7573 u24 24) u88 88),Z2236,Z2236⟩,Z3357⟩,⟨⟨Z548,(R Z4971 u103 103),Z548,Z548⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5669 u60 60) u124 124),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u45 Z2384 45),Z3656⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4110 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,Z5125,Z926,Z926⟩,⟨(R Z1813 u103 103),(R (R Z6947 u24 24) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2678 u124 124)⟩,⟨⟨Z261,(R (R Z4663 u60 60) u124 124),Z261,Z261⟩,⟨(R Z1118 u24 24),(R (R Z5310 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z2116 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2995 u124 124)⟩,⟨⟨Z459,(R (R Z4835 u60 60) u124 124),Z459,Z459⟩,⟨Z1358,(R (R Z5518 u60 60) u124 124),Z1358,Z1358⟩,⟨(R Z2265 u60 60),(R (R Z7650 u24 24) u88 88),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3458⟩,⟨⟨Z573,Z5002,Z573,Z573⟩,⟨(R u29 Z1509 29),(R Z5730 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z2458 u16 16) u64 64),Z3729⟩⟩,⟨⟨⟨Z88,Z4247,Z88,Z88⟩,⟨Z980,(R (R (R Z5169 u60 60) u103 103) u124 124),Z980,Z980⟩,⟨Z1847,(R (R Z7108 u24 24) u88 88),Z1847,Z1847⟩,(R u102 Z2777 102)⟩,⟨⟨(R u102 Z291 102),Z4739,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1170 u24 24),Z5376,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2172,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z2172,Z2172⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z495,(R (R Z4895 u60 60) u124 124),Z495,Z495⟩,⟨Z1408,Z5566,Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z7776,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3528⟩,⟨⟨Z601,Z5042,Z601,Z601⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2514 113),Z3771⟩⟩,⟨⟨⟨Z141,(R (R Z4410 u60 60) u124 124),Z141,Z141⟩,⟨Z1005,Z5212,Z1005,Z1005⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z7199 u16 16) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z323,Z4766,Z323,Z323⟩,⟨Z1278,Z5431,Z1278,Z1278⟩,⟨Z2198,(R (R Z7472 u16 16) u80 80),Z2198,Z2198⟩,Z3318⟩,⟨⟨Z511,Z4932,Z511,Z511⟩,⟨Z1440,(R Z5609 u103 103),Z1440,Z1440⟩,(R u45 Z2333 45),Z3589⟩,⟨⟨(R Z696 u13 13),Z5074,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6767 u24 24) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2550 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5107 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1749 102),(R (R Z6827 u24 24) u88 88),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u113 Z2614 113)⟩,⟨⟨Z192,Z4564,Z192,Z192⟩,⟨(R u93 Z1070 93),Z5261,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2000 u40 40),(R (R Z7334 u24 24) u88 88),(R Z2000 u40 40),(R Z2000 u40 40)⟩,Z2963⟩,⟨⟨Z380,Z4808,Z380,Z380⟩,⟨Z1337,(R Z5481 u103 103),Z1337,Z1337⟩,⟨Z2240,Z7628,Z2240,Z2240⟩,Z3392⟩,⟨⟨Z555,Z4980,Z555,Z555⟩,⟨(R u93 Z1489 93),Z5687,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u63 (R u45 Z2394 45) 63),Z3682⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4116,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z933,Z5133,Z933,Z933⟩,⟨Z1818,(R (R Z6979 u24 24) u88 88),Z1818,Z1818⟩,(R u113 Z2708 113)⟩,⟨⟨Z276,(R (R Z4684 u60 60) u124 124),Z276,Z276⟩,⟨Z1128,(R (R Z5324 u60 60) u124 124),Z1128,Z1128⟩,⟨Z2136,(R (R Z7413 u16 16) u80 80),Z2136,Z2136⟩,(R u63 Z3011 63)⟩,⟨⟨Z471,(R (R Z4846 u60 60) u124 124),Z471,Z471⟩,⟨Z1369,Z5527,Z1369,Z1369⟩,⟨Z2270,(R (R Z7656 u24 24) u88 88),Z2270,Z2270⟩,Z3464⟩,⟨⟨Z580,Z5007,Z580,Z580⟩,⟨(R u93 Z1529 93),Z5736,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u128 (R u104 Z2469 104) 128),Z3738⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4302 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z985,(R (R Z5175 u60 60) u124 124),Z985,Z985⟩,⟨(R u104 Z1851 104),(R (R Z7113 u24 24) u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R Z2782 u120 120)⟩,⟨⟨Z300,(R (R Z4748 u60 60) u124 124),Z300,Z300⟩,⟨Z1186,Z5397,Z1186,Z1186⟩,⟨Z2178,(R (R Z7438 u16 16) u80 80),Z2178,Z2178⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z499,Z4907,Z499,Z499⟩,⟨Z1412,(R (R Z5584 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z7828,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3538⟩,⟨⟨Z611,(R (R Z5054 u60 60) u124 124),Z611,Z611⟩,⟨(R u29 Z1567 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2518 113),Z3823⟩⟩,⟨⟨⟨Z162,Z4444,Z162,Z162⟩,⟨Z1023,Z5217,Z1023,Z1023⟩,⟨(R u104 (R u102 Z1954 102) 104),Z7209,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩,⟨⟨Z332,Z4771,Z332,Z332⟩,⟨(R u93 Z1292 93),Z5437,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2210,(R (R Z7501 u24 24) u88 88),Z2210,Z2210⟩,Z3323⟩,⟨⟨Z519,Z4945,Z519,Z519⟩,⟨Z1447,(R Z5630 u103 103),Z1447,Z1447⟩,(R u109 Z2356 109),Z3614⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5081,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u128 Z1639 128),(R (R Z6782 u16 16) u80 80),(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u113 Z2554 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4038 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5113,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z6849,Z1765,Z1765⟩,Z2626⟩,⟨⟨(R u65 Z221 65),(R Z4624 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),Z5275,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z7364,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,Z2978⟩,⟨⟨(R u1 Z408 1),(R Z4818 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z5488,Z1347,Z1347⟩,⟨Z2246,(R (R Z7637 u24 24) u88 88),Z2246,Z2246⟩,Z3412⟩,⟨⟨Z559,(R (R Z4988 u60 60) u124 124),Z559,Z559⟩,⟨(R u29 Z1501 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u63 (R u45 Z2398 45) 63),Z3706⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4164,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z953,Z5141,Z953,Z953⟩,⟨Z1826,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z1826,Z1826⟩,(R u56 Z2736 56)⟩,⟨⟨(R u102 Z283 102),(R (R Z4722 u60 60) u124 124),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1143 u88 88),Z5341,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2156,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z2156,Z2156⟩,Z3041⟩,⟨⟨Z477,(R (R Z4856 u60 60) u124 124),Z477,Z477⟩,⟨Z1383,Z5535,Z1383,Z1383⟩,⟨Z2281,(R (R Z7669 u24 24) u88 88),Z2281,Z2281⟩,Z3489⟩,⟨⟨(R Z587 u16 16),Z5019,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5750 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2506 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4332,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,(R (R Z5184 u60 60) u124 124),Z991,Z991⟩,⟨Z1860,Z7159,Z1860,Z1860⟩,(R u63 (R u56 Z2796 56) 63)⟩,⟨⟨Z308,Z4753,Z308,Z308⟩,⟨(R Z1195 u88 88),Z5403,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2183,(R (R Z7448 u16 16) u80 80),Z2183,Z2183⟩,(R u128 Z3306 128)⟩,⟨⟨Z503,(R Z4913 u103 103),Z503,Z503⟩,⟨Z1416,(R (R Z5595 u60 60) u124 124),Z1416,Z1416⟩,(R u109 Z2315 109),Z3563⟩,⟨⟨Z615,Z5061,Z615,Z615⟩,⟨(R u93 Z1581 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2524 49),Z3830⟩⟩,⟨⟨⟨Z176,Z4469,Z176,Z176⟩,⟨Z1030,Z5228,Z1030,Z1030⟩,⟨(R u104 (R u102 Z1963 102) 104),Z7241,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u49 Z2895 49)⟩,⟨⟨Z347,(R (R Z4781 u60 60) u124 124),Z347,Z347⟩,⟨Z1307,(R Z5446 u103 103),Z1307,Z1307⟩,⟨Z2219,(R (R Z7508 u24 24) u88 88),Z2219,Z2219⟩,Z3331⟩,⟨⟨Z539,Z4950,Z539,Z539⟩,⟨Z1456,Z5636,Z1456,Z1456⟩,(R u109 (R u102 Z2360 102) 109),Z3619⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5088,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6787 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2558 113),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z772 u77 77) u80 80),Z5095,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6819 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2591 49)⟩,⟨⟨Z184,(R Z4521 u103 103),Z184,Z184⟩,⟨(R Z1038 u88 88),(R Z5239 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 Z1969 102),(R (R Z7298 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z352 u103 103),Z4792,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1328,(R Z5456 u103 103),Z1328,Z1328⟩,⟨Z2231,(R (R Z7568 u24 24) u88 88),Z2231,Z2231⟩,Z3341⟩,⟨⟨Z545,(R (R Z4963 u60 60) u124 124),Z545,Z545⟩,⟨(R u29 Z1470 29),(R Z5655 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2365 109),Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4064,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z920,Z5121,Z920,Z920⟩,⟨Z1799,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z1799,Z1799⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R Z244 u77 77),(R Z4643 u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1114,(R (R Z5295 u60 60) u124 124),Z1114,Z1114⟩,⟨Z2107,(R (R Z7400 u16 16) u80 80),Z2107,Z2107⟩,Z2991⟩,⟨⟨(R u65 Z446 65),Z4827,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R (R Z5500 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2255,(R (R Z7647 u24 24) u88 88),Z2255,Z2255⟩,Z3452⟩,⟨⟨Z565,Z4997,Z565,Z565⟩,⟨(R u29 Z1506 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2435,Z3721⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4242 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z968,(R (R Z5154 u60 60) u124 124),Z968,Z968⟩,⟨Z1834,(R (R Z7078 u16 16) u80 80),Z1834,Z1834⟩,(R u102 Z2768 102)⟩,⟨⟨(R u102 Z288 102),Z4735,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1148,Z5358,Z1148,Z1148⟩,⟨Z2166,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z2166,Z2166⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z489,(R (R Z4886 u60 60) u124 124),Z489,Z489⟩,⟨Z1394,(R Z5560 u103 103),Z1394,Z1394⟩,⟨(R Z2293 u124 124),Z7734,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3503⟩,⟨⟨Z594,Z5037,Z594,Z594⟩,⟨(R u29 Z1554 29),(R (R Z5786 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2511 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4361,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,Z5203,Z999,Z999⟩,⟨Z1868,(R (R Z7195 u16 16) u80 80),Z1868,Z1868⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z317,(R Z4760 u103 103),Z317,Z317⟩,⟨Z1200,Z5424,Z1200,Z1200⟩,⟨Z2188,(R (R Z7468 u16 16) u80 80),Z2188,Z2188⟩,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z508,Z4919,Z508,Z508⟩,⟨Z1427,Z5602,Z1427,Z1427⟩,Z2329,Z3575⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5068,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1606,(R (R Z6736 u24 24) u88 88),Z1606,Z1606⟩,(R u49 Z2530 49),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3976,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5100,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1735 u38 38),(R (R Z6824 u24 24) u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u113 Z2605 113)⟩,⟨⟨Z189,(R (R Z4543 u60 60) u124 124),Z189,Z189⟩,⟨Z1042,(R (R Z5255 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1993,(R (R Z7320 u24 24) u88 88),Z1993,Z1993⟩,Z2946⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4802,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1333,Z5462,Z1333,Z1333⟩,⟨Z2237,(R (R Z7574 u24 24) u88 88),Z2237,Z2237⟩,Z3372⟩,⟨⟨Z550,Z4974,Z550,Z550⟩,⟨(R u93 Z1484 93),(R Z5680 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u63 (R u45 Z2385 45) 63),Z3665⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4111 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z930,Z5127,Z930,Z930⟩,⟨(R Z1814 u103 103),(R (R Z6959 u24 24) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z264,(R (R Z4664 u60 60) u124 124),Z264,Z264⟩,⟨(R Z1119 u24 24),Z5316,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2121 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2996 u124 124)⟩,⟨⟨Z465,Z4836,Z465,Z465⟩,⟨Z1359,Z5521,Z1359,Z1359⟩,⟨(R Z2266 u60 60),(R (R Z7653 u24 24) u88 88),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3460⟩,⟨⟨Z574,(R Z5004 u103 103),Z574,Z574⟩,⟨(R u29 Z1510 29),Z5732,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4256,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z981,(R Z5170 u103 103),Z981,Z981⟩,⟨Z1848,(R (R Z7109 u24 24) u88 88),Z1848,Z1848⟩,Z2778⟩,⟨⟨(R u102 Z292 102),Z4740,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1171 u24 24),(R (R Z5379 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2174,(R (R Z7434 u16 16) u80 80),Z2174,Z2174⟩,(R u128 Z3195 128)⟩,⟨⟨Z496,(R (R Z4901 u60 60) u124 124),Z496,Z496⟩,⟨Z1409,(R (R Z5569 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z7778,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3530⟩,⟨⟨Z605,(R (R Z5044 u60 60) u124 124),Z605,Z605⟩,⟨(R u29 Z1564 29),(R Z5826 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2515 113),Z3773⟩⟩,⟨⟨⟨Z158,(R (R Z4412 u60 60) u124 124),Z158,Z158⟩,⟨Z1009,(R Z5214 u103 103),Z1009,Z1009⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z7203 u24 24) u88 88),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z328,Z4768,Z328,Z328⟩,⟨(R u93 Z1281 93),Z5432,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2199,(R (R Z7476 u16 16) u80 80),Z2199,Z2199⟩,Z3319⟩,⟨⟨Z512,(R (R Z4934 u60 60) u124 124),Z512,Z512⟩,⟨Z1442,(R (R Z5614 u60 60) u124 124),Z1442,Z1442⟩,(R u45 Z2335 45),Z3591⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5075,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6779 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2551 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4001,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5108,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1755 102),Z6839,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u113 Z2615 113)⟩,⟨⟨Z193,(R (R Z4579 u60 60) u124 124),Z193,Z193⟩,⟨(R u93 Z1076 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2001 u40 40),(R (R Z7336 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2964⟩,⟨⟨(R u104 Z386 104),(R (R Z4810 u60 60) u124 124),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1343,(R Z5482 u103 103),Z1343,Z1343⟩,⟨Z2242,(R (R Z7633 u24 24) u88 88),Z2242,Z2242⟩,Z3393⟩,⟨⟨Z556,(R Z4983 u103 103),Z556,Z556⟩,⟨(R u93 Z1490 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2395 45),Z3684⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4128,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,(R (R Z5135 u60 60) u124 124),Z934,Z934⟩,⟨Z1820,(R (R Z6980 u24 24) u88 88),Z1820,Z1820⟩,(R u113 Z2720 113)⟩,⟨⟨(R u102 Z277 102),Z4687,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1139,(R Z5332 u103 103),Z1139,Z1139⟩,⟨Z2150,(R (R Z7414 u16 16) u80 80),Z2150,Z2150⟩,(R u63 Z3016 63)⟩,⟨⟨Z472,Z4847,Z472,Z472⟩,⟨Z1370,(R (R Z5529 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2272,(R (R Z7657 u24 24) u88 88),Z2272,Z2272⟩,Z3465⟩,⟨⟨Z581,(R (R Z5009 u60 60) u124 124),Z581,Z581⟩,⟨(R u93 Z1530 93),Z5738,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u128 (R u104 Z2475 104) 128),Z3741⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4308,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z986,Z5176,Z986,Z986⟩,⟨Z1854,(R (R Z7114 u24 24) u88 88),Z1854,Z1854⟩,Z2787⟩,⟨⟨Z302,Z4749,Z302,Z302⟩,⟨Z1187,Z5398,Z1187,Z1187⟩,⟨Z2179,(R (R Z7444 u16 16) u80 80),Z2179,Z2179⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z500,Z4908,Z500,Z500⟩,⟨Z1413,Z5587,Z1413,Z1413⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3540⟩,⟨⟨(R Z612 u80 80),Z5057,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5841,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2519 113),Z3826⟩⟩,⟨⟨⟨Z165,(R (R Z4457 u60 60) u124 124),Z165,Z165⟩,⟨Z1024,(R (R Z5219 u60 60) u124 124),Z1024,Z1024⟩,⟨(R u102 Z1956 102),(R (R Z7227 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩,⟨⟨Z334,Z4773,Z334,Z334⟩,⟨(R u93 Z1293 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2211,(R (R Z7503 u24 24) u88 88),Z2211,Z2211⟩,Z3325⟩,⟨⟨Z522,Z4946,Z522,Z522⟩,⟨Z1450,Z5632,Z1450,Z1450⟩,(R u109 (R u102 Z2357 102) 109),Z3615⟩,⟨⟨(R Z722 u77 77),Z5082,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u128 Z1645 128),(R (R Z6783 u16 16) u80 80),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u113 Z2555 113),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4039 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,Z5115,Z883,Z883⟩,⟨Z1770,Z6850,Z1770,Z1770⟩,(R u56 Z2647 56)⟩,⟨⟨(R u65 Z226 65),(R Z4625 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1091,(R Z5285 u103 103),Z1091,Z1091⟩,⟨(R u104 (R u102 Z2071 102) 104),Z7377,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,Z2979⟩,⟨⟨(R u1 Z414 1),Z4819,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1348,(R (R Z5491 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2247,(R (R Z7641 u24 24) u88 88),Z2247,Z2247⟩,Z3417⟩,⟨⟨Z561,Z4989,Z561,Z561⟩,⟨(R u29 Z1502 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2409 109),Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4178 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z954,Z5142,Z954,Z954⟩,⟨Z1827,(R (R Z7071 u16 16) u80 80),Z1827,Z1827⟩,Z2743⟩,⟨⟨Z284,(R (R Z4723 u60 60) u124 124),Z284,Z284⟩,⟨(R Z1144 u88 88),(R Z5344 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2157,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z2157,Z2157⟩,Z3045⟩,⟨⟨Z478,(R (R Z4865 u60 60) u124 124),Z478,Z478⟩,⟨Z1386,(R (R Z5539 u60 60) u124 124),Z1386,Z1386⟩,⟨Z2283,(R (R Z7670 u24 24) u88 88),Z2283,Z2283⟩,Z3493⟩,⟨⟨(R Z588 u16 16),(R Z5031 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1534 93),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2507 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4340 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,(R (R Z5190 u60 60) u124 124),Z992,Z992⟩,⟨(R u104 Z1861 104),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u56 Z2797 56)⟩,⟨⟨Z309,Z4754,Z309,Z309⟩,⟨(R Z1196 u88 88),(R (R Z5405 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2184,(R (R Z7454 u16 16) u80 80),Z2184,Z2184⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z504,Z4914,Z504,Z504⟩,⟨Z1419,Z5596,Z1419,Z1419⟩,(R u109 Z2318 109),Z3564⟩,⟨⟨(R Z616 u80 80),Z5062,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5860 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2525 49),Z3842⟩⟩,⟨⟨⟨Z177,Z4488,Z177,Z177⟩,⟨Z1031,Z5230,Z1031,Z1031⟩,⟨(R u104 (R u102 Z1964 102) 104),Z7242,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z348 u103 103),Z4784,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1309,Z5447,Z1309,Z1309⟩,⟨Z2222,(R (R Z7509 u24 24) u88 88),Z2222,Z2222⟩,Z3333⟩,⟨⟨Z541,Z4953,Z541,Z541⟩,⟨(R Z1461 u124 124),Z5638,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u109 Z2361 109),Z3620⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5089,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6788 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2579 49),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z5096,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6820 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2602 113)⟩,⟨⟨Z185,Z4528,Z185,Z185⟩,⟨Z1039,(R (R Z5244 u60 60) u124 124),Z1039,Z1039⟩,⟨(R u102 Z1975 102),(R (R Z7300 u16 16) u80 80),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u113 Z2933 113)⟩,⟨⟨Z353,(R (R Z4796 u60 60) u124 124),Z353,Z353⟩,⟨Z1329,Z5457,Z1329,Z1329⟩,⟨Z2232,(R (R Z7571 u24 24) u88 88),Z2232,Z2232⟩,Z3351⟩,⟨⟨Z546,Z4964,Z546,Z546⟩,⟨(R u29 Z1474 29),Z5656,(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2382,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z921,Z5122,Z921,Z921⟩,⟨Z1800,(R (R Z6935 u16 16) u80 80),Z1800,Z1800⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z247,(R (R Z4661 u60 60) u124 124),Z247,Z247⟩,⟨(R Z1116 u24 24),(R (R Z5300 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z2110 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z447 65),(R Z4830 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R (R Z5506 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2257,(R (R Z7648 u24 24) u88 88),Z2257,Z2257⟩,Z3454⟩,⟨⟨Z567,(R (R Z4999 u60 60) u124 124),Z567,Z567⟩,⟨(R u29 Z1507 29),(R Z5725 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z2456 u40 40) u64 64),Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4243 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z970,(R Z5165 u103 103),Z970,Z970⟩,⟨Z1838,(R (R Z7083 u24 24) u88 88),Z1838,Z1838⟩,Z2769⟩,⟨⟨(R u102 Z289 102),Z4736,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1167,(R (R Z5360 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2170,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z2170,Z2170⟩,Z3158⟩,⟨⟨Z491,Z4887,Z491,Z491⟩,⟨Z1395,(R Z5561 u103 103),Z1395,Z1395⟩,⟨(R Z2294 u124 124),Z7735,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3506⟩,⟨⟨Z595,(R (R Z5039 u60 60) u124 124),Z595,Z595⟩,⟨(R u29 Z1555 29),(R Z5817 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2512 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4390 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1003,(R (R Z5205 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1871,(R (R Z7196 u16 16) u80 80),Z1871,Z1871⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z318,Z4761,Z318,Z318⟩,⟨Z1254,Z5426,Z1254,Z1254⟩,⟨Z2189,(R (R Z7469 u16 16) u80 80),Z2189,Z2189⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z509,Z4922,Z509,Z509⟩,⟨Z1430,(R (R Z5605 u60 60) u124 124),Z1430,Z1430⟩,(R u45 Z2330 45),Z3582⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z5070 u60 60) u124 124),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6749 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2532 49),Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3989,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5103,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R (R Z6825 u24 24) u88 88),Z1736,Z1736⟩,(R u113 Z2612 113)⟩,⟨⟨Z190,Z4547,Z190,Z190⟩,⟨(R u29 Z1044 29),Z5258,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1996,(R (R Z7332 u24 24) u88 88),Z1996,Z1996⟩,Z2952⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z4805 u103 103),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1335,(R Z5465 u103 103),Z1335,Z1335⟩,⟨Z2238,(R (R Z7576 u24 24) u88 88),Z2238,Z2238⟩,Z3375⟩,⟨⟨Z551,(R (R Z4976 u60 60) u124 124),Z551,Z551⟩,⟨(R u93 Z1485 93),(R Z5682 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2386 45),Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4112 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z931,Z5131,Z931,Z931⟩,⟨Z1815,(R (R Z6972 u24 24) u88 88),Z1815,Z1815⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R Z270 u38 38),Z4667,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1121 u24 24),(R Z5319 u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2122 109),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2998 u124 124)⟩,⟨⟨Z466,(R Z4841 u103 103),Z466,Z466⟩,⟨Z1360,Z5525,Z1360,Z1360⟩,⟨(R Z2268 u60 60),(R (R Z7654 u24 24) u88 88),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3462⟩,⟨⟨Z575,Z5005,Z575,Z575⟩,⟨(R u93 Z1527 93),Z5733,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3735⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4268,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z983,Z5172,Z983,Z983⟩,⟨(R u104 Z1849 104),(R (R Z7111 u24 24) u88 88),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u102 Z2779 102)⟩,⟨⟨(R u102 Z293 102),(R Z4743 u103 103),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1172 u24 24),(R Z5392 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2175,(R (R Z7435 u16 16) u80 80),Z2175,Z2175⟩,(R u128 Z3197 128)⟩,⟨⟨Z497,Z4904,Z497,Z497⟩,⟨Z1410,(R (R Z5574 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2302 45),Z7785,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3531⟩,⟨⟨Z606,Z5045,Z606,Z606⟩,⟨(R u29 Z1565 29),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2516 113),Z3793⟩⟩,⟨⟨⟨Z159,Z4425,Z159,Z159⟩,⟨Z1017,Z5215,Z1017,Z1017⟩,⟨(R u104 (R u102 Z1951 102) 104),Z7205,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u56 Z2841 56)⟩,⟨⟨Z329,Z4769,Z329,Z329⟩,⟨(R u93 Z1286 93),(R Z5435 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2205,(R (R Z7481 u16 16) u80 80),Z2205,Z2205⟩,Z3320⟩,⟨⟨Z513,Z4935,Z513,Z513⟩,⟨Z1444,(R Z5626 u103 103),Z1444,Z1444⟩,(R u45 Z2336 45),Z3596⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5076,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6780 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2552 113),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5109,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1756 102),Z6841,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4580 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),Z5270,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2002 u40 40),(R (R Z7338 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2965⟩,⟨⟨(R u104 Z392 104),Z4811,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1344,(R Z5483 u103 103),Z1344,Z1344⟩,⟨Z2243,(R (R Z7634 u24 24) u88 88),Z2243,Z2243⟩,Z3395⟩,⟨⟨Z557,Z4985,Z557,Z557⟩,⟨(R u93 Z1493 93),Z5691,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u63 (R u45 Z2396 45) 63),Z3686⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4134,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z5136,Z936,Z936⟩,⟨Z1821,(R (R Z7038 u16 16) u80 80),Z1821,Z1821⟩,(R Z2731 u125 125)⟩,⟨⟨Z281,(R (R Z4699 u60 60) u124 124),Z281,Z281⟩,⟨Z1140,Z5335,Z1140,Z1140⟩,⟨Z2151,(R (R Z7416 u16 16) u80 80),Z2151,Z2151⟩,(R u63 Z3018 63)⟩,⟨⟨Z475,(R Z4851 u103 103),Z475,Z475⟩,⟨Z1376,Z5532,Z1376,Z1376⟩,⟨Z2275,(R (R Z7667 u24 24) u88 88),Z2275,Z2275⟩,Z3467⟩,⟨⟨Z585,Z5010,Z585,Z585⟩,⟨(R u93 Z1531 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u128 (R u104 Z2478 104) 128),Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4314,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,(R (R Z5180 u60 60) u124 124),Z988,Z988⟩,⟨(R u104 Z1856 104),Z7133,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u56 Z2793 56)⟩,⟨⟨Z305,Z4751,Z305,Z305⟩,⟨Z1190,(R (R Z5400 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2180,(R (R Z7446 u16 16) u80 80),Z2180,Z2180⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z501,Z4909,Z501,Z501⟩,⟨Z1414,(R Z5590 u103 103),Z1414,Z1414⟩,(R u109 Z2313 109),Z3542⟩,⟨⟨(R Z613 u80 80),Z5058,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5844 u60 60) u124 124),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2520 113),Z3827⟩⟩,⟨⟨⟨Z172,(R (R Z4458 u60 60) u124 124),Z172,Z172⟩,⟨Z1025,Z5222,Z1025,Z1025⟩,⟨(R u104 (R u102 Z1961 102) 104),Z7238,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩,⟨⟨Z340,(R Z4776 u103 103),Z340,Z340⟩,⟨(R u93 Z1299 93),Z5441,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2212,(R (R Z7505 u24 24) u88 88),Z2212,Z2212⟩,Z3326⟩,⟨⟨Z525,Z4947,Z525,Z525⟩,⟨Z1451,Z5633,Z1451,Z1451⟩,(R u109 Z2358 109),Z3617⟩,⟨⟨Z724,Z5083,Z724,Z724⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6784 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2556 113),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4040 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z5116,Z894,Z894⟩,⟨Z1784,Z6863,Z1784,Z1784⟩,(R Z2652 u60 60)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,(R Z5286 u103 103),Z1095,Z1095⟩,⟨(R (R u104 (R Z2081 u103 103) 104) u120 120),Z7386,(R (R u104 (R Z2081 u103 103) 104) u120 120),(R (R u104 (R Z2081 u103 103) 104) u120 120)⟩,Z2982⟩,⟨⟨(R u65 Z434 65),Z4821,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z5492,Z1349,Z1349⟩,⟨Z2249,(R (R Z7643 u24 24) u88 88),Z2249,Z2249⟩,Z3434⟩,⟨⟨Z562,Z4991,Z562,Z562⟩,⟨(R u29 Z1503 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2412 109),Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4179 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z959,(R (R Z5145 u60 60) u124 124),Z959,Z959⟩,⟨Z1828,(R (R Z7072 u16 16) u80 80),Z1828,Z1828⟩,(R u56 Z2745 56)⟩,⟨⟨Z285,(R (R Z4724 u60 60) u124 124),Z285,Z285⟩,⟨(R Z1145 u88 88),(R (R Z5349 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2158,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z2158,Z2158⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z483,(R Z4876 u103 103),Z483,Z483⟩,⟨Z1388,(R Z5543 u103 103),Z1388,Z1388⟩,⟨Z2286,(R (R Z7671 u24 24) u88 88),Z2286,Z2286⟩,Z3495⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5033 u60 60) u103 103) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2508 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4344,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z993,Z5194,Z993,Z993⟩,⟨(R u104 Z1862 104),(R (R Z7191 u16 16) u80 80),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u63 Z2802 63)⟩,⟨⟨Z310,Z4755,Z310,Z310⟩,⟨(R Z1197 u88 88),(R (R Z5409 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2185,(R (R Z7455 u16 16) u80 80),Z2185,Z2185⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z505,Z4915,Z505,Z505⟩,⟨Z1421,Z5598,Z1421,Z1421⟩,(R u109 Z2319 109),Z3566⟩,⟨⟨(R Z617 u80 80),Z5063,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5866 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2526 49),Z3845⟩⟩,⟨⟨⟨Z178,(R (R Z4502 u60 60) u124 124),Z178,Z178⟩,⟨Z1035,(R (R Z5232 u60 60) u124 124),Z1035,Z1035⟩,⟨(R u104 (R u102 Z1965 102) 104),Z7280,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u49 Z2907 49)⟩,⟨⟨(R Z349 u103 103),Z4785,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1321,Z5448,Z1321,Z1321⟩,⟨Z2225,Z7546,Z2225,Z2225⟩,Z3335⟩,⟨⟨Z542,Z4955,Z542,Z542⟩,⟨(R Z1463 u124 124),(R (R Z5640 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u109 Z2362 109),Z3632⟩,⟨⟨(R Z750 u13 13),Z5090,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6794 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2586 49),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z5097,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6822 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2603 113)⟩,⟨⟨Z187,Z4529,Z187,Z187⟩,⟨(R Z1040 u88 88),Z5245,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1989,(R (R Z7301 u16 16) u80 80),Z1989,Z1989⟩,(R u113 Z2939 113)⟩,⟨⟨Z354,Z4800,Z354,Z354⟩,⟨Z1330,Z5458,Z1330,Z1330⟩,⟨Z2235,(R (R Z7572 u24 24) u88 88),Z2235,Z2235⟩,Z3352⟩,⟨⟨Z547,Z4966,Z547,Z547⟩,⟨(R u29 Z1477 29),(R (R Z5660 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2383 45),Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4092 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R (R Z5124 u60 60) u124 124),Z922,Z922⟩,⟨(R Z1812 u103 103),(R (R Z6941 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R Z2677 u120 120)⟩,⟨⟨Z249,(R (R Z4662 u60 60) u124 124),Z249,Z249⟩,⟨(R Z1117 u24 24),(R (R Z5304 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2115 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z455 u77 77),Z4831,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1357,(R Z5513 u103 103),Z1357,Z1357⟩,⟨Z2260,(R (R Z7649 u24 24) u88 88),Z2260,Z2260⟩,Z3456⟩,⟨⟨Z569,Z5000,Z569,Z569⟩,⟨(R u29 Z1508 29),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2457 u16 16) u40 40),Z3726⟩⟩,⟨⟨⟨Z87,(R (R Z4244 u60 60) u124 124),Z87,Z87⟩,⟨Z979,(R Z5166 u103 103),Z979,Z979⟩,⟨(R Z1844 u40 40),(R (R Z7107 u24 24) u88 88),(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u102 Z2770 102)⟩,⟨⟨Z290,Z4738,Z290,Z290⟩,⟨(R Z1169 u24 24),(R (R Z5370 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2171,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z2171,Z2171⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z492,(R (R Z4891 u60 60) u124 124),Z492,Z492⟩,⟨Z1407,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z7748,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3517⟩,⟨⟨Z599,Z5040,Z599,Z599⟩,⟨(R u29 Z1556 29),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2513 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4396,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,Z5209,Z1004,Z1004⟩,⟨(R Z1894 u38 38),(R (R Z7198 u16 16) u80 80),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨Z320,(R (R Z4765 u60 60) u124 124),Z320,Z320⟩,⟨(R u29 Z1255 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,(R (R Z7470 u16 16) u80 80),Z2197,Z2197⟩,Z3317⟩,⟨⟨Z510,Z4925,Z510,Z510⟩,⟨(R Z1437 u60 60),Z5606,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u45 Z2332 45),Z3585⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5071,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6764 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2549 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3992,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5104,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1737 u38 38),(R (R Z6826 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2613 113)⟩,⟨⟨Z191,(R Z4560 u103 103),Z191,Z191⟩,⟨Z1065,(R Z5260 u103 103),Z1065,Z1065⟩,⟨(R Z1998 u40 40),(R (R Z7333 u24 24) u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z2953⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4806,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1336,(R (R Z5470 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2239,Z7619,Z2239,Z2239⟩,Z3385⟩,⟨⟨Z554,Z4979,Z554,Z554⟩,⟨(R u93 Z1486 93),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2393 45),Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4115,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z5132,Z932,Z932⟩,⟨(R Z1817 u103 103),(R (R Z6973 u24 24) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2682 49)⟩,⟨⟨Z275,(R (R Z4683 u60 60) u124 124),Z275,Z275⟩,⟨Z1127,Z5320,Z1127,Z1127⟩,⟨Z2133,(R (R Z7412 u16 16) u80 80),Z2133,Z2133⟩,Z2999⟩,⟨⟨Z470,Z4842,Z470,Z470⟩,⟨Z1368,Z5526,Z1368,Z1368⟩,⟨Z2269,(R (R Z7655 u24 24) u88 88),Z2269,Z2269⟩,Z3463⟩,⟨⟨Z579,Z5006,Z579,Z579⟩,⟨(R u93 Z1528 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3737⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4288,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z984,Z5173,Z984,Z984⟩,⟨(R u104 Z1850 104),(R (R Z7112 u24 24) u88 88),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u102 Z2780 102)⟩,⟨⟨Z294,Z4744,Z294,Z294⟩,⟨(R Z1173 u24 24),(R (R (R Z5394 u60 60) u103 103) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2177,(R (R Z7437 u16 16) u80 80),Z2177,Z2177⟩,(R Z3209 u125 125)⟩,⟨⟨Z498,Z4905,Z498,Z498⟩,⟨Z1411,(R (R Z5578 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u45 Z2303 45),Z7821,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3536⟩,⟨⟨Z607,(R (R Z5048 u60 60) u124 124),Z607,Z607⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2517 113),Z3799⟩⟩,⟨⟨⟨Z160,(R Z4439 u103 103),Z160,Z160⟩,⟨Z1018,Z5216,Z1018,Z1018⟩,⟨(R u104 (R u102 Z1953 102) 104),Z7208,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨⟨Z331,Z4770,Z331,Z331⟩,⟨(R u93 Z1287 93),Z5436,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,(R (R Z7489 u24 24) u88 88),Z2209,Z2209⟩,Z3321⟩,⟨⟨Z518,Z4937,Z518,Z518⟩,⟨Z1445,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1445,Z1445⟩,(R u45 Z2339 45),Z3613⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5077,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2553 113),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4024,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5112 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,Z6842,Z1762,Z1762⟩,(R u113 Z2617 113)⟩,⟨⟨(R u1 Z207 1),Z4584,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1082 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z7341 u24 24) u88 88),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4815,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1345,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1345,Z1345⟩,⟨Z2244,(R (R Z7636 u24 24) u88 88),Z2244,Z2244⟩,Z3399⟩,⟨⟨Z558,Z4986,Z558,Z558⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5693,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u45 Z2397 45),Z3703⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4152,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z941,(R Z5140 u103 103),Z941,Z941⟩,⟨Z1822,(R (R Z7056 u24 24) u88 88),Z1822,Z1822⟩,Z2734⟩,⟨⟨(R u102 Z282 102),(R (R Z4700 u60 60) u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1142 u88 88),(R (R Z5337 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2152,(R (R Z7419 u16 16) u80 80),Z2152,Z2152⟩,(R Z3023 u60 60)⟩,⟨⟨Z476,Z4852,Z476,Z476⟩,⟨Z1380,(R Z5534 u103 103),Z1380,Z1380⟩,⟨Z2277,(R (R Z7668 u24 24) u88 88),Z2277,Z2277⟩,Z3488⟩,⟨⟨(R Z586 u16 16),(R (R Z5018 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2505 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4320,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,Z5181,Z989,Z989⟩,⟨(R u104 Z1857 104),Z7154,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u63 (R u56 Z2795 56) 63)⟩,⟨⟨Z307,Z4752,Z307,Z307⟩,⟨Z1193,Z5401,Z1193,Z1193⟩,⟨Z2182,(R (R Z7447 u16 16) u80 80),Z2182,Z2182⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z502,Z4910,Z502,Z502⟩,⟨Z1415,Z5591,Z1415,Z1415⟩,(R u109 Z2314 109),Z3559⟩,⟨⟨(R Z614 u80 80),Z5060,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2521 113),Z3829⟩⟩,⟨⟨⟨Z175,Z4462,Z175,Z175⟩,⟨Z1029,Z5224,Z1029,Z1029⟩,⟨(R u104 (R u102 Z1962 102) 104),Z7239,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z2893⟩,⟨⟨Z343,Z4777,Z343,Z343⟩,⟨Z1304,Z5443,Z1304,Z1304⟩,⟨Z2215,(R (R Z7506 u24 24) u88 88),Z2215,Z2215⟩,Z3327⟩,⟨⟨Z531,(R (R Z4949 u60 60) u124 124),Z531,Z531⟩,⟨Z1453,(R (R Z5635 u60 60) u124 124),Z1453,Z1453⟩,(R u109 Z2359 109),Z3618⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5085 u60 60) u124 124),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1659,(R (R Z6786 u16 16) u80 80),Z1659,Z1659⟩,(R u113 Z2557 113),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z906,(R Z5119 u103 103),Z906,Z906⟩,⟨Z1788,(R (R Z6920 u24 24) u88 88),Z1788,Z1788⟩,Z2664⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1102,(R Z5287 u103 103),Z1102,Z1102⟩,⟨Z2083,(R (R Z7398 u16 16) u80 80),Z2083,Z2083⟩,Z2989⟩,⟨⟨(R u65 Z440 65),(R (R Z4823 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,Z5494,Z1353,Z1353⟩,⟨Z2251,(R (R Z7645 u24 24) u88 88),Z2251,Z2251⟩,Z3437⟩,⟨⟨Z563,Z4995,Z563,Z563⟩,⟨(R u29 Z1504 29),(R Z5709 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u109 Z2421 109),Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4180 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z960,Z5146,Z960,Z960⟩,⟨Z1832,(R (R Z7075 u16 16) u80 80),Z1832,Z1832⟩,(R u56 Z2749 56)⟩,⟨⟨(R u102 Z286 102),Z4733,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1146,Z5350,Z1146,Z1146⟩,⟨Z2159,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z2159,Z2159⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z486,(R (R (R Z4880 u60 60) u103 103) u124 124),Z486,Z486⟩,⟨Z1389,(R (R Z5548 u60 60) u124 124),Z1389,Z1389⟩,⟨(R Z2289 u124 124),(R (R Z7674 u24 24) u88 88),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3498⟩,⟨⟨(R Z591 u16 16),(R Z5034 u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2509 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4358 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z997,Z5196,Z997,Z997⟩,⟨(R u104 Z1863 104),(R (R Z7192 u16 16) u80 80),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u63 Z2807 63)⟩,⟨⟨Z314,Z4756,Z314,Z314⟩,⟨(R Z1198 u88 88),(R (R Z5415 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2186,(R (R Z7456 u16 16) u80 80),Z2186,Z2186⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z506,Z4916,Z506,Z506⟩,⟨Z1424,(R Z5600 u103 103),Z1424,Z1424⟩,(R u109 Z2322 109),Z3568⟩,⟨⟨Z671,(R Z5065 u103 103),Z671,Z671⟩,⟨(R u93 Z1591 93),(R (R Z6719 u24 24) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2528 49),Z3848⟩⟩,⟨⟨⟨Z181,(R (R Z4503 u60 60) u124 124),Z181,Z181⟩,⟨(R Z1036 u88 88),Z5235,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z7293 u16 16) u80 80),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z350 u103 103),Z4786,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1322,(R (R Z5451 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2229,Z7562,Z2229,Z2229⟩,Z3337⟩,⟨⟨Z543,(R Z4958 u103 103),Z543,Z543⟩,⟨(R u29 Z1468 29),(R (R Z5644 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 (R u102 Z2363 102) 109),Z3633⟩,⟨⟨Z768,Z5091,Z768,Z768⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6800,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2587 49),Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25094 ok25094)
