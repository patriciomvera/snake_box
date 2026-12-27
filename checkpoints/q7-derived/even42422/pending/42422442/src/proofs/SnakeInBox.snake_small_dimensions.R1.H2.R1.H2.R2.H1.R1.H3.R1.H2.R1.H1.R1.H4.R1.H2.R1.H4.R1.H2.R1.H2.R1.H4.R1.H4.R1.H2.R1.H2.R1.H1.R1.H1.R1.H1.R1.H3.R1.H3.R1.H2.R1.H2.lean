import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s31121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 57349) (lf 57349)) (node (lf 972878684850651272) (lf 10201186328) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094009373) (lf 129751499767816) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 127554489745446) (lf 1843423) (lf 1843423))) (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 100616656707719) (lf 8264916051025648255006) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575395639430) (lf 1146892) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 140753461313646) (lf 7449927719) (lf 7449927719))) (node (node (lf 711647915559436422) (lf 954862087988478004) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11142328850567594852390) (lf 98967589650476) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510223433) (lf 8560117993903508357140) (lf 6510223433) (lf 6510223433)) (lf 16309182643)) (node (node (lf 7822230220957885309060) (lf 98965710602256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107957927) (lf 117659824472116) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 107764488110136) (lf 135804116066455) (lf 135804116066455)) (lf 3178761))) (node (node (node (lf 872488965) (lf 3457353) (lf 872488965) (lf 872488965)) (node (lf 1288081174635470862) (lf 92369446043676) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4228243487) (lf 8560036922513145774088) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474265) (lf 9076734924254977064998) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9597722763) (lf 734172511369134104) (lf 9597722763) (lf 9597722763)) (node (lf 31338833158153) (lf 864777995108745246) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 7674521152677973508110) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638249700) (lf 7969885260326791331908) (lf 15638249700) (lf 15638249700))) (node (node (lf 114908697059465) (lf 5235081251) (lf 114908697059465) (lf 114908697059465)) (node (lf 7717969971) (lf 963864884029276204) (lf 7717969971) (lf 7717969971)) (node (lf 64327403610181) (lf 7305658333195195957270) (lf 64327403610181) (lf 64327403610181)) (lf 65427854778423)) (node (node (lf 100615985504407) (lf 702645109988229144) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 12885491776) (lf 1515577) (lf 1515577)) (node (lf 48933972287513) (lf 127556637229126) (lf 48933972287513) (lf 48933972287513)) (lf 3408153))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (node (lf 1466531) (lf 8264952078723155656732) (lf 1466531) (lf 1466531)) (node (lf 1441222253865320504) (lf 7674674271766769500168) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1990887) (lf 127556503011396) (lf 1990887) (lf 1990887))) (node (node (lf 10537246859) (lf 963856087936163868) (lf 10537246859) (lf 10537246859)) (node (lf 1044936279962468488) (lf 7895981175048344272936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906463885) (lf 127552879132686) (lf 15906463885) (lf 15906463885)) (node (lf 130307833233580) (lf 8707800060372300988486) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1220629) (lf 14362001475) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 7822284274044454305838) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307415701) (lf 7969930271034297679894) (lf 119311307415701) (lf 119311307415701)) (lf 17249001711)) (node (node (lf 7896026205551422750854) (lf 6420241640352802766872) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719513) (lf 15033172040) (lf 106115288719513) (lf 106115288719513)) (node (lf 778323) (lf 140751984918616) (lf 778323) (lf 778323)) (lf 3195173))) (node (node (node (lf 10134610055) (lf 3162467) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113757855906) (lf 954848888547295260) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663171) (lf 8560226073697495678984) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 130855843250256) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863553039) (lf 11275624488) (lf 43433863553039) (lf 43433863553039)) (node (lf 11068532857727317475340) (lf 963862685006020648) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523139599) (lf 118757188632596) (lf 44535523139599) (lf 44535523139599)) (node (lf 8657936465) (lf 9003074071839315427408) (lf 8657936465) (lf 8657936465))) (node (node (lf 117110136283283) (lf 6641530507245635469328) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 8264961099116549947444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 114360350015526) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3162371)) (node (node (lf 10330573028832560971784) (lf 8264952076524132401176) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1414164371881738282) (lf 81372987424776) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6241820701) (lf 108862657576996) (lf 6241820701) (lf 6241820701)) (lf 3408175)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 1279072875734867980) (lf 117657945423896) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12953559213) (lf 6125057697579801018376) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 140748629475366) (lf 1826975) (lf 1826975))) (node (node (lf 84122371432581) (lf 3416479) (lf 84122371432581) (lf 84122371432581)) (node (lf 6715398561535624495238) (lf 7895990176750040891422) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 40136939708425) (lf 90169349013516) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 7674728341350577111096) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 12080144436) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384971431) (lf 8264961094718503436332) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206673) (lf 9002983966861419020308) (lf 15101206673) (lf 15101206673)) (lf 7852679221)) (node (node (lf 30238650343447) (lf 105562780467216) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505339063) (lf 105565330604086) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 127555697705016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3440975) (lf 2483200005) (lf 2483200005)) (node (lf 104464276177038) (lf 774704903049543708) (lf 104464276177038) (lf 104464276177038)) (node (lf 1581247) (lf 107761266884616) (lf 1581247) (lf 1581247)) (node (lf 1013431976714764496) (lf 107764488110136) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 909820592747806859) (lf 864780748853870616) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 92919941079177) (lf 954849988058873886) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 107761669537806) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638233256) (lf 8560226106682844512324) (lf 15638233256) (lf 15638233256))) (node (node (lf 114358941237388) (lf 589891) (lf 114358941237388) (lf 114358941237388)) (node (lf 16308936883) (lf 116559775957036) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 108861718052886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577880279)) (node (node (lf 118209782161559) (lf 6346391613663047041048) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558569) (lf 7896161332227578953792) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691792317210304249880) (lf 135253218738246) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3391773))) (node (node (node (lf 1543577607) (lf 3391835) (lf 1543577607) (lf 1543577607)) (node (lf 55528357437477) (lf 7896026204447548293148) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115624304824) (lf 7969876220142187741192) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 135253084520516) (lf 1925315) (lf 1925315))) (node (node (lf 9731940485) (lf 774708756708950046) (lf 9731940485) (lf 9731940485)) (node (lf 90068884478223274941366282) (lf 8264925063722461151272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906611409) (lf 7674728318260832927758) (lf 15906611409) (lf 15906611409)) (node (lf 7449731119) (lf 9002983994349209714758) (lf 7449731119) (lf 7449731119))) (node (node (lf 29139004497941) (lf 15033983072) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 963865983540854830) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406084) (lf 1343524) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140753999085790)) (node (node (lf 48929945346069) (lf 774702704026288152) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973658265) (lf 14362001486) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827037) (lf 140753058660456) (lf 1827037) (lf 1827037)) (lf 3162407))) (node (node (node (lf 13355901063) (lf 3211625) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 8265096193911231774748) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 8560262102494514708488) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241445) (lf 127557845188696) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789794823) (lf 94562832375852) (lf 43432789794823) (lf 43432789794823)) (node (lf 130304812884133) (lf 123156577386536) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465414) (lf 140747421515796) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657395038999380048) (lf 9003074076237361938520) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 99516071190661) (lf 85771570872336) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 105565196386356) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 140748629475366) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3227907)) (node (node (lf 101715094462601) (lf 100065759117336) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 82472499068936) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 134151425392676) (lf 15101304989) (lf 15101304989)) (lf 3277107)))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 120958896808084) (lf 7084261378811794538524) (lf 120958896808084) (lf 120958896808084)) (node (lf 12684992669) (lf 7969732104954111623176) (lf 12684992669) (lf 12684992669)) (node (lf 12987084341976450695256) (lf 9445561719338782097446) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 6198790635083801870468) (lf 3539325) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 810734799580200990) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 108861046964236) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 9076689898154307928120) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 12215148598) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071961176664260774) (lf 7896071249239915102252) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430150867) (lf 114359276273686) (lf 14430150867) (lf 14430150867)) (lf 134706483601589)) (node (node (lf 30238650327047) (lf 116557896908816) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968418967) (lf 1008906378532208694) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 114362363281476) (lf 53332287348821) (lf 53332287348821)) (lf 3375377))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 999903581552427150) (lf 783712101901647900) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819226783) (lf 127552476479496) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214430691536) (lf 127555697705016) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 24740152582149) (lf 963853888912908312) (lf 24740152582149) (lf 24740152582149)) (node (lf 101716168319113) (lf 1008893184392675358) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175328513094792527882) (lf 127552879132686) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943787) (lf 8560262135479863541828) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675923) (lf 1335374) (lf 1543675923) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 7896017207143898185774) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530437) (lf 134150485868566) (lf 119311307530437) (lf 119311307530437)) (lf 16577650871)) (node (node (lf 100615985488007) (lf 7084261376612771282968) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542169) (lf 117660629778496) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622493337) (lf 129756331606096) (lf 123709622493337) (lf 123709622493337)) (lf 3522845))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 95119098552453) (lf 7822284264148849655836) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441922744) (lf 9445615746041636225032) (lf 140750441922744) (lf 140750441922744)) (node (lf 8929278100447367282850) (lf 127556637229126) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049477) (lf 89620801503262) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452171) (lf 98967321215016) (lf 11745452171) (lf 11745452171)) (node (lf 14832672909) (lf 8781587005880947834894) (lf 14832672909) (lf 14832672909)) (node (lf 7449976937) (lf 9445831952908610863174) (lf 7449976937) (lf 7449976937))) (node (node (lf 46731190509573) (lf 6420151563962208682000) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973740197) (lf 1008901980485697582) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 114360215797796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 135255903944894)) (node (node (lf 31337759285257) (lf 94568200896536) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992472) (lf 123159530176596) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827019) (lf 140753863966836) (lf 1827019) (lf 1827019)) (lf 3309863))) (node (node (node (lf 40133852209159) (lf 3457393) (lf 40133852209159) (lf 40133852209159)) (node (lf 56628003266567) (lf 123155772080156) (lf 56628003266567) (lf 56628003266567)) (node (lf 1630279) (lf 9003056017858387312648) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 140751984918616) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 13087637548) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062944631225090188) (lf 7895990184446622285868) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929432590) (lf 91269397528596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7986913395)) (node (node (lf 117108525670533) (lf 6420223621556246741008) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508503) (lf 12080185396) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881991) (lf 1704016) (lf 122610110881991) (lf 122610110881991)) (lf 3326211)) (node (node (lf 119307280490633) (lf 7896071238244798824472) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548349) (lf 91268592222216) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 8707836070477622345764) (lf 1826911) (lf 1826911)) (lf 3408183)))) (node (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 34636696838159) (lf 8264852999531353325596) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362592303) (lf 6789149491433807593480) (lf 4362592303) (lf 4362592303)) (node (lf 123710025179345) (lf 7969930279830390702118) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 756688309946753158) (lf 864770297789153296) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 57727112241189) (lf 7822239229252087496734) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 81373390077966) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 9002947957855609290808) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225023080250851340) (lf 12885426211) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8781505959233624260750) (lf 954857684640268332) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 135249997512726) (lf 14430134419) (lf 14430134419)) (lf 134706416484532)) (node (node (lf 87421443301523) (lf 6346382606463792283672) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 117659958689846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348761) (lf 134153572876356) (lf 53332287348761) (lf 53332287348761)) (lf 3522833))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 417827) (lf 6715425576528734748700) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 135249057988616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 140749837434936) (lf 1990885) (lf 1990885))) (node (node (lf 86321394720907) (lf 810737553593761820) (lf 86321394720907) (lf 86321394720907)) (node (lf 828755251310133384) (lf 117658348077086) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15906513099) (lf 8707610878401625505806) (lf 15906513099) (lf 15906513099)) (node (lf 7315742765) (lf 9445777908613570691140) (lf 7315742765) (lf 7315742765))) (node (node (lf 12013723795) (lf 14228414548) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864371) (lf 7822239238048180518958) (lf 64325255864371) (lf 64325255864371)) (node (lf 117112149942421) (lf 7969822184643240591382) (lf 117112149942421) (lf 117112149942421)) (lf 1711438234930479164)) (node (node (lf 7895918115861830975622) (lf 86871619387416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719541) (lf 123151745400904) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866687640) (lf 127557845188696) (lf 123159866687640) (lf 123159866687640)) (lf 3473695))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9597689991) (lf 9597689991)) (node (lf 99517413499013) (lf 85767142047772) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 8707754990291166740488) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 140750776959046) (lf 7047258149) (lf 7047258149))) (node (node (lf 6346382602072256233604) (lf 10603487262) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 105564391079976) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963874826322060) (lf 101165002326036) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7449944145) (lf 9002983999846767853648) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516071190675) (lf 684626313432203280) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 8265105211006091182126) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 1359910) (lf 48934106488855) (lf 48934106488855)) (lf 8657838145)) (node (node (lf 10330428896601853558792) (lf 8264925054926368129048) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499755) (lf 8707493781512778776584) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 7969741127546529169444) (lf 6510321749) (lf 6510321749)) (lf 3375405))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 8264898036627138740254) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126458200121538) (lf 9445831918823750402056) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449944167) (lf 140753058660456) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938927759) (lf 11678277678) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433647) (lf 810742496161595436) (lf 1433647) (lf 1433647)) (node (lf 44535523123217) (lf 134150351650836) (lf 44535523123217) (lf 44535523123217)) (lf 16443662547)) (node (node (lf 7822122132367603810436) (lf 7084324422609508073488) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855654) (lf 12080234548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 1949806) (lf 135804116164807) (lf 135804116164807)) (lf 3482023)) (node (node (lf 972861642219094152) (lf 10201137176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 532541) (lf 108860778528776) (lf 532541) (lf 532541)) (node (lf 6376054863) (lf 107763280150566) (lf 6376054863) (lf 6376054863)) (lf 3277113))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1286173) (lf 8265096191712208519192) (lf 1286173) (lf 1286173)) (node (lf 499757) (lf 130851011411976) (lf 499757) (lf 499757)) (node (lf 15101321375) (lf 129753513033766) (lf 15101321375) (lf 15101321375))) (node (node (lf 84122371432583) (lf 3219847) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617059360903) (lf 94568603549726) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 114358605185036) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 135256305746036) (lf 7986798631) (lf 7986798631))) (node (node (lf 783705509597364358) (lf 963869287243235380) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11142328842320922066958) (lf 7084369473998944649260) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53331750363153) (lf 9002839851673342902292) (lf 53331750363153) (lf 53331750363153)) (lf 1108019665060905138)) (node (node (lf 1237015) (lf 819734302253563920) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 123157382692916) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 108863999754296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211529))) (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (node (lf 10551960982613777367054) (lf 6420241642551826022428) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575607) (lf 8707610875103090622472) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474257) (lf 8560262118987189125158) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624254603) (lf 774708756306296856) (lf 13624254603) (lf 13624254603)) (node (lf 57728185999397) (lf 7822284265248361283614) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333810761) (lf 91268994875406) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108541542568) (lf 8560181070686570725444) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114908697043081) (lf 5235081283) (lf 114908697043081) (lf 114908697043081)) (node (lf 92487031301390908245950482) (lf 1008900880974069804) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972254741) (lf 7674593214670058078230) (lf 48933972254741) (lf 48933972254741)) (lf 1684411689229664310)) (node (node (lf 118208171548823) (lf 7895909108658213191704) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558581) (lf 963875879145553984) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287234073) (lf 129755660517446) (lf 53332287234073) (lf 53332287234073)) (lf 3424537))) (node (node (node (lf 7231862348606289805445) (lf 3211609) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 98966515908636) (lf 1351717) (lf 1351717)) (node (lf 1441222253865304120) (lf 8560117987306438590472) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1892547) (lf 129755526299716) (lf 1892547) (lf 1892547))) (node (node (lf 11610988683) (lf 10940022812) (lf 11610988683) (lf 11610988683)) (node (lf 1044936279962452104) (lf 8264916056523206393896) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14832771269) (lf 129751902421006) (lf 14832771269) (lf 14832771269)) (node (lf 1957999) (lf 9002947965552190685254) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496403) (lf 15033172003) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864341) (lf 8265006131814288850990) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 8707800033984021921814) (lf 134705007206597) (lf 134705007206597)) (lf 17249001663)) (node (node (lf 1253401) (lf 6641602569237720039448) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 963886874261880910) (lf 101717107875993) (lf 101717107875993)) (node (lf 778315) (lf 129757942218856) (lf 778315) (lf 778315)) (lf 3260709))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 963856087936253980) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 8707800026287440527368) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 134154378182736) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750411) (lf 819749701120606252) (lf 25840603750411) (lf 25840603750411)) (node (lf 11068532865973856059404) (lf 1008898681950814248) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 61028331806735) (lf 127553281785876) (lf 61028331806735) (lf 61028331806735)) (node (lf 8657903697) (lf 9076870055333542608976) (lf 8657903697) (lf 8657903697))) (node (node (lf 86321931657349) (lf 6715317483540607893520) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 100067638165556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 118758396592166) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3187075)) (node (node (lf 84122774184073) (lf 98966247473176) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 8707529810309797806088) (lf 1564861) (lf 1564861)) (node (lf 761885) (lf 118758262374436) (lf 761885) (lf 761885)) (lf 3457327)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 10478164998020038557708) (lf 123155503644696) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953559197) (lf 90169080578056) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 7231952430489609371686) (lf 1843297) (lf 1843297))) (node (node (lf 92918464454789) (lf 3441021) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486322024707362447522) (lf 8264925058224903012382) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933703852103) (lf 91268860657676) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257863) (lf 8560172056890246201400) (lf 15638257863) (lf 15638257863))) (node (node (lf 1187857) (lf 864791194952532022) (lf 1187857) (lf 1187857)) (node (lf 131403384971407) (lf 100067101294636) (lf 131403384971407) (lf 131403384971407)) (node (lf 15034097808) (lf 1228822) (lf 15034097808) (lf 15034097808)) (lf 7852564565)) (node (node (lf 47830836387863) (lf 79170072281104) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 954863182198407222) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 129754720993336) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162383))) (node (node (node (lf 4630683653) (lf 3457359) (lf 4630683653) (lf 4630683653)) (node (lf 122056462221454) (lf 7822194192156302082076) (lf 122056462221454) (lf 122056462221454)) (node (lf 12819292335) (lf 108860778528776) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 108863999754296) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1155085) (lf 83568118489112) (lf 1155085) (lf 1155085)) (node (lf 101716168335497) (lf 10603790366) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135164195684672269221896) (lf 108861181181966) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 8707800059272789360708) (lf 7449976939) (lf 7449976939))) (node (node (lf 114358941237384) (lf 1597512) (lf 114358941237384) (lf 114358941237384)) (node (lf 12282388627) (lf 117659287601196) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 114359276273686) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880247)) (node (node (lf 100615985488019) (lf 6420178589958019465240) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558553) (lf 8265096213702441074752) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509781) (lf 140750776959046) (lf 123709622509781) (lf 123709622509781)) (lf 3440925))) (node (node (node (lf 2617319431) (lf 3473755) (lf 2617319431) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 8264961085922410414108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 8560172030501967134728) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 140750642741316) (lf 1925283) (lf 1925283))) (node (node (lf 95118293082253) (lf 783715955963707422) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745468587) (lf 95668786282536) (lf 11745468587) (lf 11745468587)) (node (lf 14832771213) (lf 7674737325460087685134) (lf 14832771213) (lf 14832771213)) (node (lf 16040943791) (lf 8707908146763358076998) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190542357) (lf 5756068777307456864272) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 11677532206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117540287063797563540) (lf 101166076067876) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140753999085758)) (node (node (lf 31337759301641) (lf 7822194189957278826520) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288604825) (lf 15033172046) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810643) (lf 134156257230956) (lf 1810643) (lf 1810643)) (lf 3211559))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 30239724216359) (lf 116558702215196) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369674949) (lf 8707836055084459556872) (lf 15369674949) (lf 15369674949)) (node (lf 16443613413) (lf 129756868477016) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863667727) (lf 94563234840611) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739076749) (lf 7084333445201925619756) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 7231862348601457147924) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1657395038999347280)) (node (node (lf 117108257235077) (lf 7084261372214724771856) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 98961281581108) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1507384) (lf 119311441748167) (lf 119311441748167)) (lf 3260675)) (node (node (lf 119307280507017) (lf 864774696171208728) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 7305586267904576503816) (lf 1564843) (lf 1564843)) (node (lf 1810645) (lf 140748495257636) (lf 1810645) (lf 1810645)) (lf 3391797)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 120958896808076) (lf 711654507863588892) (lf 120958896808076) (lf 120958896808076)) (node (lf 864795044384964764) (lf 8560027915313891016712) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 12987084341976450695248) (lf 7674728331454972461094) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 684626317392527492) (lf 3383707) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1384489) (lf 8264952079822667284510) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 118756651761676) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 7969930289725995352120) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361882121) (lf 12214362166) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071952929991475342) (lf 8265006130714777223212) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309199059) (lf 118757322850326) (lf 16309199059) (lf 16309199059)) (lf 134705544077493)) (node (node (lf 47830836371463) (lf 117657408552976) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968320663) (lf 12214452278) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 118760409858116) (lf 48934106603593) (lf 48934106603593)) (lf 3408145))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 303139) (lf 7895990175650529263644) (lf 303139) (lf 303139)) (node (lf 1564847) (lf 129751499767816) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 129754720993336) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957921293) (lf 10939990040) (lf 24740957921293) (lf 24740957921293)) (node (lf 128105521160357) (lf 10603839518) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925323) (lf 134149948997646) (lf 1925323) (lf 1925323)) (node (lf 1071986469458493610) (lf 8707836088069808390212) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10134659219) (lf 639043) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 8264952088618760306734) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 135249997512726) (lf 134704738771155) (lf 134704738771155)) (lf 135805189939383)) (node (node (lf 118208171532423) (lf 711652309242986520) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339638497305) (lf 123158187999296) (lf 31339638497305) (lf 31339638497305)) (node (lf 123159866687700) (lf 130855843250256) (lf 123159866687700) (lf 123159866687700)) (lf 3359007))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (node (lf 125905692598437) (lf 7896071240443822080028) (lf 125905692598437) (lf 125905692598437)) (node (lf 140750441906360) (lf 7674737322161552801800) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876069) (lf 129755660517446) (lf 1876069) (lf 1876069))) (node (node (lf 10537246853) (lf 86866653634590) (lf 10537246853) (lf 10537246853)) (node (lf 15772016811) (lf 8264961092519480180776) (lf 15772016811) (lf 15772016811)) (node (lf 15906414733) (lf 8707836058382994440206) (lf 15906414733) (lf 15906414733)) (node (lf 8657952877) (lf 8560262142076933308496) (lf 8657952877) (lf 8657952877))) (node (node (lf 46732801187861) (lf 6641512492847125954576) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025331) (lf 11677581358) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834291348) (lf 118758262374436) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2105473)) (node (node (lf 48929945329673) (lf 783709903281045528) (lf 48929945329673) (lf 48929945329673)) (node (lf 833265998702641304) (lf 123159664394326) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1728715) (lf 91270471270436) (lf 1728715) (lf 1728715)) (lf 3326247))) (node (node (node (lf 40133315338245) (lf 3482023) (lf 40133315338245) (lf 40133315338245)) (node (lf 88858040197222780681601030) (lf 6420223629252828135454) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 9445777875628221857800) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 129757942218856) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387275) (lf 95668451000366) (lf 96216999387275) (lf 96216999387275)) (node (lf 1062952877763674252) (lf 8264925065921484406828) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712209) (lf 101165002326036) (lf 1712209) (lf 1712209)) (lf 7852679219)) (node (node (lf 117110136348821) (lf 756683907470262288) (lf 117110136348821) (lf 117110136348821)) (node (lf 30239992635415) (lf 954862082686828596) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 1769560) (lf 135804250415303) (lf 135804250415303)) (lf 3350935)) (node (node (lf 119309428007061) (lf 8265006119719660945432) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575925) (lf 1114120) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 8707908128071660404772) (lf 6510338135) (lf 6510338135)) (lf 3424567)))) (node (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 1288063580368977934) (lf 86871887822876) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592287) (lf 7305658325498614562824) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490649) (lf 8707800042780114944038) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 756688309946753156) (lf 10939924496) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 31338833174537) (lf 8264961087021922041886) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120437257) (lf 6051198666989325418510) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 9076734934150581715000) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080250851336) (lf 12886237248) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1466419) (lf 963864884029227052) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 140747555733526) (lf 16309182611) (lf 16309182611)) (lf 1103514964915290292)) (node (node (lf 100615582834835) (lf 6420169582758764707864) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 123157516910646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106505241) (lf 140750642741316) (lf 48934106505241) (lf 48934106505241)) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 1351843) (lf 810733699665920028) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601592) (lf 140746616209416) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876163) (lf 108864805060676) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743115) (lf 85766739353628) (lf 95117487743115) (lf 95117487743115)) (node (lf 1044936279962468516) (lf 123155906297886) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14027415693) (lf 9002758783581515202574) (lf 14027415693) (lf 14027415693)) (node (lf 892973) (lf 9445831951809099235396) (lf 892973) (lf 892973))) (node (node (lf 14161207443) (lf 14227767363) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412517) (lf 7896026214343152943150) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007239381) (lf 9076626829067826954262) (lf 134705007239381) (lf 134705007239381)) (lf 1711438234930348092)) (node (node (lf 7896026205551489900690) (lf 756688305114120216) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107974313) (lf 639048) (lf 101717107974313) (lf 101717107974313)) (node (lf 123159866671256) (lf 129756868477016) (lf 123159866671256) (lf 123159866671256)) (lf 3490079))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 125906229502117) (lf 954848888547246108) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 9002902895471056437256) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 118761215164496) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 10940039198) (lf 1171471) (lf 1171471)) (node (lf 59926403964965) (lf 92364211814440) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472298791052) (lf 107762072190996) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 8657952849) (lf 8707908152260916215888) (lf 8657952849) (lf 8657952849))) (node (node (lf 117108257235091) (lf 7822104113566684741648) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025317) (lf 117659421818926) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 101166210285606) (lf 65426915254295) (lf 65426915254295)) (lf 8657838145)) (node (node (lf 10330573011789929414664) (lf 95667712540696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516147) (lf 78074452492296) (lf 516147) (lf 516147)) (node (lf 794717) (lf 8560036937906308562980) (lf 794717) (lf 794717)) (lf 3391789))) (node (node (node (lf 40134926016521) (lf 3277175) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617059377319) (lf 92369580261406) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661100425350) (lf 78074720927756) (lf 117661100425350) (lf 117661100425350)) (node (lf 7047274535) (lf 130857722298476) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 819754099167117364) (lf 96217938911371) (lf 96217938911371)) (node (lf 25841409253391) (lf 7822230229749414133804) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223439) (lf 7231952420594004721684) (lf 6510223439) (lf 6510223439)) (lf 16443662515)) (node (node (lf 7822230220957885309074) (lf 94567664025616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407855638) (lf 8265096207105371308084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 1998964) (lf 118211661586583) (lf 118211661586583)) (lf 3514795)) (node (node (lf 972878684850667668) (lf 954846689524039704) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094074925) (lf 114358336749576) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 108862791794726) (lf 6376054815) (lf 6376054815)) (lf 3359035))))) (node (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 1279055281468375052) (lf 116558433779736) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 499741) (lf 134149546344456) (lf 499741) (lf 499741)) (node (lf 1827031) (lf 134151559610406) (lf 1827031) (lf 1827031))) (node (node (lf 92918464454791) (lf 3375485) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005875364007) (lf 783713201815928862) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 127552744914956) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 140753863966836) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206245908618) (lf 963869282075697204) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11142328850567594852366) (lf 7822239236948668891180) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436416017) (lf 8707800032884510294036) (lf 5436416017) (lf 5436416017)) (lf 2007157)) (node (node (lf 17044108140563) (lf 100065222246416) (lf 17044108140563) (lf 17044108140563)) (node (lf 135802102669491) (lf 864791189248278582) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191327264458147414166) (lf 114361557975096) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260681))) (node (node (node (lf 1409392645) (lf 3359055) (lf 1409392645) (lf 1409392645)) (node (lf 105014031999119) (lf 6641602571436743295004) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575599) (lf 9002758780282980319240) (lf 12953575599) (lf 12953575599)) (node (lf 141302345441489) (lf 8707836071577133973542) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11476787339) (lf 810737553325326360) (lf 11476787339) (lf 11476787339)) (node (lf 57727112224777) (lf 8265006123018195828766) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852041) (lf 1163278) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108541542568) (lf 8707755023276515573828) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 79724123619464) (lf 117653516124227) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282405043) (lf 11543363628) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 101165136543766) (lf 64327403610133) (lf 64327403610133)) (lf 13798700558169410289718)) (node (node (lf 100615582834823) (lf 8264843990133075312664) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813353) (lf 1008911876090347584) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691792317210438565912) (lf 130855172161606) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3490073))) (node (node (node (lf 1105927) (lf 3277145) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 7084369465202851627036) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744825) (lf 7305793433487435923464) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 130855037943876) (lf 1892515) (lf 1892515))) (node (node (lf 86321394720901) (lf 10469531676) (lf 86321394720901) (lf 86321394720901)) (node (lf 1400875) (lf 94569274638376) (lf 1400875) (lf 1400875)) (node (lf 15906513093) (lf 134149948997646) (lf 15906513093) (lf 15906513093)) (node (lf 7449960495) (lf 8560262136579375169606) (lf 7449960495) (lf 7449960495))) (node (node (lf 29139004465171) (lf 15033720928) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987297813) (lf 105564793733166) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 9076734915458884042774) (lf 121510330671253) (lf 121510330671253)) (lf 17248936159)) (node (node (lf 13745439023113) (lf 7084324427007554584600) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703145) (lf 14227767374) (lf 106115288703145) (lf 106115288703145)) (node (lf 680011) (lf 130857453863016) (lf 680011) (lf 680011)) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 1008892084881047580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 8781587002582412951560) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 135253889826896) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789794827) (lf 864785697394393132) (lf 43432789794827) (lf 43432789794827)) (node (lf 11068532865973856010252) (lf 11274928168) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 61028197556295) (lf 129752305074196) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395038999380072) (lf 8707908156658962727000) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 99516339658901) (lf 702640711539064848) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 7896071253637961613364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 127554489745446) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195139)) (node (node (lf 101715094462613) (lf 819738700300075032) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 82472499068936) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 127554355527716) (lf 15101305045) (lf 15101305045)) (lf 3506479)))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 1138823) (lf 1138823)) (node (lf 103364630315148) (lf 6346391615862070296604) (lf 103364630315148) (lf 103364630315148)) (node (lf 12685058221) (lf 6789140484234552836104) (lf 12685058221) (lf 12685058221)) (node (lf 106390194929471084095537232) (lf 7674674288259443916838) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 92919001325701) (lf 3473789) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486285992611741450374) (lf 95668115193886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 7231871351402665394188) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 7969885253729721565240) (lf 15638257831) (lf 15638257831))) (node (node (lf 9346855575561) (lf 100060793061411) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384938639) (lf 864785691690139692) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 101165136543766) (lf 1728595) (lf 1728595)) (lf 7852564533)) (node (node (lf 47832447000599) (lf 9664266256) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 12214403126) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 140749837434936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211535))) (node (node (node (lf 4630814725) (lf 3490127) (lf 4630814725) (lf 4630814725)) (node (lf 122058542669974) (lf 7895981168451274506268) (lf 122058542669974) (lf 122058542669974)) (node (lf 12819292319) (lf 114358336749576) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942032) (lf 114361557975096) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 15944059559947) (lf 83568118751256) (lf 15944059559947) (lf 15944059559947)) (node (lf 128105521160359) (lf 954849988058923038) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485861384) (lf 114358739402766) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040960235) (lf 8781587035567761784900) (lf 16040960235) (lf 16040960235))) (node (node (lf 114358941221000) (lf 117653516173347) (lf 114358941221000) (lf 114358941221000)) (node (lf 16308953267) (lf 123156845821996) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 118757322850326) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577781975)) (node (node (lf 118208171532435) (lf 6641539518842936737816) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772715033) (lf 116561118134336) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441764505) (lf 118761215164496) (lf 119311441764505) (lf 119311441764505)) (lf 3473693))) (node (node (node (lf 4764803079) (lf 3490139) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414891845003001860) (lf 100066027552796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151800) (lf 8707745983091911983112) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 114362497499206) (lf 1990851) (lf 1990851))) (node (node (lf 10537279629) (lf 819744752982736926) (lf 10537279629) (lf 10537279629)) (node (lf 11611234443) (lf 810740296735686696) (lf 11611234443) (lf 11611234443)) (node (lf 15906513037) (lf 7969885230639977381902) (lf 15906513037) (lf 15906513037)) (node (lf 16040911023) (lf 9003056051943247773766) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801155093) (lf 5829855753602429288464) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025196665124454420) (lf 954858784151945262) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834406036) (lf 107763145932836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140753998954686)) (node (node (lf 48929945346057) (lf 7895981166252251250712) (lf 48929945346057) (lf 48929945346057)) (node (lf 7084382990303170461848) (lf 8265105231896812109908) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1810635) (lf 135255768875116) (lf 1810635) (lf 1810635)) (lf 3227943))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 30239724199943) (lf 8265105201110486532124) (lf 30239724199943) (lf 30239724199943)) (node (lf 14295801989) (lf 9002983960264349253640) (lf 14295801989) (lf 14295801989)) (node (lf 15906676933) (lf 134154915053656) (lf 15906676933) (lf 15906676933))) (node (node (lf 81604190059559036492267526) (lf 11543085091) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 846771849111306380) (lf 783720897994670124) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364581849158054887438) (lf 7969732111551181389844) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1657395038865129552)) (node (node (lf 117110136316053) (lf 86871082516496) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 954862082686779444) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415315) (lf 1605700) (lf 135804250415315) (lf 135804250415315)) (lf 3285391)) (node (node (lf 119309428007063) (lf 864774696573861912) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 8707538817509052563464) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 8560118002699601379364) (lf 14832803997) (lf 14832803997)) (lf 3424565)))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 990895282651824268) (lf 711654508266242076) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1564735) (lf 8707601867903835865096) (lf 1564735) (lf 1564735)) (node (lf 12987084341976450662480) (lf 9002893904764476096550) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 756683911430455428) (lf 774698303698001936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31338833174565) (lf 98966650126366) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 135249326424076) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 8707800052675719594040) (lf 16577781959) (lf 16577781959))) (node (node (lf 1224988445433233416) (lf 105558351282211) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1071961176664260750) (lf 105564659515436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 127553416003606) (lf 14295916691) (lf 14295916691)) (lf 134706416615636)) (node (node (lf 47832447049751) (lf 123154966773776) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 116560447045686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603545) (lf 127556503011396) (lf 48934106603545) (lf 48934106603545)) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 319523) (lf 8264925057125391384604) (lf 319523) (lf 319523)) (node (lf 1564831) (lf 130851011411976) (lf 1564831) (lf 1564831)) (node (lf 1892581) (lf 130854232637496) (lf 1892581) (lf 1892581))) (node (node (lf 24740957888517) (lf 10201096216) (lf 24740957888517) (lf 24740957888517)) (node (lf 128104447385737) (lf 116558836432926) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663115) (lf 140747018862606) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 9002983993249698086980) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 1597518) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 98967723868206) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530389) (lf 7305739397988488773654) (lf 119311307530389) (lf 119311307530389)) (lf 1112522164304265398)) (node (node (lf 118209782210711) (lf 7822131139562495524888) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953443865) (lf 116553870327880) (lf 35737953443865) (lf 35737953443865)) (node (lf 1008925627905638552) (lf 134154378182736) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3408159))) (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (node (lf 99517145063557) (lf 8265006121918684200988) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 7969885227341442498568) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 130855172161606) (lf 7852597349) (lf 7852597349))) (node (node (lf 11610988677) (lf 107212987547678) (lf 11610988677) (lf 11610988677)) (node (lf 8633859947400709554314) (lf 100066832859176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472298791108) (lf 82473304375316) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7449976913) (lf 8707836094666878156880) (lf 7449976913) (lf 7449976913))) (node (node (lf 83418980840614172431630340) (lf 7084234350616960499728) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 7896161322331974303790) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 127554355527716) (lf 1761367) (lf 1761367)) (lf 1056865)) (node (node (lf 48932092846101) (lf 7822203197156533583896) (lf 48932092846101) (lf 48932092846101)) (node (lf 864792845495894168) (lf 76974940848136) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 122060556353738) (lf 6789149506826970382372) (lf 122060556353738) (lf 122060556353738)) (lf 3162411))) (node (node (node (lf 40133852209157) (lf 3162487) (lf 40133852209157) (lf 40133852209157)) (node (lf 88859811084653856798556166) (lf 7084306415907579953182) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 8781713103371979554824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369543845) (lf 130857453863016) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365063) (lf 1008913530592428078) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709974640019669132) (lf 95669054717996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 107762072190996) (lf 53331750412361) (lf 53331750412361)) (lf 7718199347)) (node (node (lf 117110136283269) (lf 92368640737296) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424633159703) (lf 963869282075787316) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 1900648) (lf 119311441649815) (lf 119311441649815)) (lf 3416479)) (node (node (lf 119309428007049) (lf 105563317338136) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575917) (lf 101164197019656) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 9003056033251550101540) (lf 6510338127) (lf 6510338127)) (lf 3473719)))) (node (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 1288081172555022350) (lf 756690504137375772) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4228309039) (lf 7674593206973476683784) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 8781587019075087368230) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1006739467) (lf 9664225296) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999399) (lf 100066161770526) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745221) (lf 9002677718788222386190) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047028777) (lf 9076770962947600744504) (lf 7047028777) (lf 7047028777))) (node (node (lf 1225023080250834952) (lf 12885450816) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 3691421747) (lf 11543314476) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 91269531746326) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 134705476960436)) (node (node (lf 118207768879251) (lf 6641530511643681980440) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 105558351347776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 114362497499206) (lf 53332287332425) (lf 53332287332425)) (lf 3277077))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 1368227) (lf 810733700068573212) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705601592) (lf 7231952413996934955016) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876131) (lf 114362363281476) (lf 1876131) (lf 1876131))) (node (node (lf 9731940491) (lf 107212853329948) (lf 9731940491) (lf 9731940491)) (node (lf 1044928033423917192) (lf 7084324435803647606824) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906463941) (lf 107761669537806) (lf 15906463941) (lf 15906463941)) (node (lf 15906726061) (lf 7969930297422576746566) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161436819) (lf 14228676692) (lf 14161436819) (lf 14161436819)) (node (lf 64324987412501) (lf 8264961095818015064110) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510599237781) (lf 7969885235038023893014) (lf 121510599237781) (lf 121510599237781)) (lf 1711438234393477180)) (node (node (lf 7896026202252887867526) (lf 8264898033328603856920) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 14227767368) (lf 101717107974297) (lf 101717107974297)) (node (lf 778333) (lf 130856380121176) (lf 778333) (lf 778333)) (lf 3522847))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 125906229436549) (lf 963856087936204828) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 9445624753240890982408) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 127557308317776) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603766799) (lf 10603749406) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926403915789) (lf 11274879016) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970471896088716) (lf 108861583835156) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8657936489) (lf 9003056057440805912656) (lf 8657936489) (lf 8657936489))) (node (node (lf 99516339626131) (lf 83572547584016) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 123156980039726) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 107763280150566) (lf 65426780905495) (lf 65426780905495)) (lf 17248821441)) (node (node (lf 10330573028832560988180) (lf 810731501045317656) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516139) (lf 8707502788712033533960) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 8707610890496253411364) (lf 6510321693) (lf 6510321693)) (lf 3457325))) (node (node (node (lf 40134926082057) (lf 3342711) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196615) (lf 7084324430306089467934) (lf 96218610196615) (lf 96218610196615)) (node (lf 126457193447558) (lf 82472767504396) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986864231) (lf 134156257230956) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911367) (lf 864790095440904244) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049777679) (lf 7896017206044386557996) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412305) (lf 7305739396888977145876) (lf 53331750412305) (lf 53331750412305)) (lf 16577880275)) (node (node (lf 7822230218758660702340) (lf 95667175669776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104703966975552176150) (lf 116560312827956) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164759) (lf 2015350) (lf 135804116164759) (lf 135804116164759)) (lf 3547567)) (node (node (lf 7969822186296669536392) (lf 963853888912998424) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094074909) (lf 118756383326216) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 114360350015526) (lf 6375989279) (lf 6375989279)) (lf 3391803))))) (node (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 1279072875734867988) (lf 8265105198911463276568) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12953559221) (lf 140746616209416) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 135251071254566) (lf 14967038111) (lf 14967038111))) (node (node (lf 92919001325703) (lf 3391869) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005338427527) (lf 7822203200455068467230) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259987013) (lf 129751768203276) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 7305793459875714990136) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206245908614) (lf 12080930868) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11142328850567594819598) (lf 7896026213243641315372) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510223377) (lf 8707836061681529323540) (lf 6510223377) (lf 6510223377)) (lf 7852679253)) (node (node (lf 30238247673875) (lf 864770298527350800) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015777091751) (lf 8265006136212335362102) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 118759604551736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3408207) (lf 2483134469) (lf 2483134469)) (node (lf 122606218043535) (lf 7084324429206577840156) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 101164197019656) (lf 12953575583) (lf 12953575583)) (node (lf 9445746397716005191888) (lf 8707908129171172032550) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 13624270987) (lf 819744752580083736) (lf 13624270987) (lf 13624270987)) (node (lf 57728185999369) (lf 105563719991326) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 101164599672846) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638249640) (lf 9002902928456405270596) (lf 15638249640) (lf 15638249640))) (node (node (lf 936828446616682632) (lf 1335368) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12148170899) (lf 7896161321232462676012) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 107762206408726) (lf 64327135043605) (lf 64327135043605)) (lf 13798700558169410289718)) (node (node (lf 118207768879239) (lf 85772107743256) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 12885540928) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691760790363645214744) (lf 134153707094086) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3375389))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1006706695) (lf 1006706695)) (node (lf 24741763391493) (lf 819740899323330588) (lf 24741763391493) (lf 24741763391493)) (node (lf 141300197728441) (lf 7674728314962298044424) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 134153572876356) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743109) (lf 13087506460) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154485291) (lf 783718699374067752) (lf 3154485291) (lf 3154485291)) (node (lf 14027366541) (lf 7674674275065304383502) (lf 14027366541) (lf 14027366541)) (node (lf 7449927727) (lf 8707836089169320017990) (lf 7449927727) (lf 7449927727))) (node (node (lf 46731190509587) (lf 15033172035) (lf 46731190509587) (lf 46731190509587)) (node (lf 93089501971846011145191444) (lf 954858784151896110) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 8707836062781040951318) (lf 134704470204565) (lf 134704470204565)) (lf 17248936127)) (node (node (lf 31337759301653) (lf 774702703623634968) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703129) (lf 1008923970718318670) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558297154291384394) (lf 134155988795496) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3326245))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 10469621788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 9002947931467330224136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 140751448047696) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750407) (lf 864785690951942188) (lf 25840603750407) (lf 25840603750407)) (node (lf 130303739125925) (lf 116559507521576) (lf 130303739125925) (lf 130303739125925)) (node (lf 43435743043599) (lf 134150351650836) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657385143260479568) (lf 8781713147352444665944) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117108525703317) (lf 7822122127965194256400) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 8265006135112823734324) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 134151559610406) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3219847)) (node (node (lf 119307280507029) (lf 8264961083723387158552) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548459) (lf 6124994647185017716744) (lf 1548459) (lf 1548459)) (node (lf 1843421) (lf 129753378816036) (lf 1843421) (lf 1843421)) (lf 3522863)))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 1204359) (lf 1204359)) (node (lf 120956816359564) (lf 6420178592157042720796) (lf 120956816359564) (lf 120956816359564)) (node (lf 12685058205) (lf 7305649318299359805448) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600517712) (lf 8560118003799113007142) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001391241) (lf 3506557) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322021408760414342) (lf 7084360459103108497438) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453641) (lf 107761535320076) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 8560181064089500958776) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 1008913531129298998) (lf 44531361898509) (lf 44531361898509)) (node (lf 855780147877691534) (lf 7822284272944942678060) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839167571) (lf 108861718052886) (lf 5839167571) (lf 5839167571)) (lf 7852433461)) (node (node (lf 47830836371475) (lf 9664315408) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669463) (lf 954863182198456374) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 108864805060676) (lf 1777753) (lf 1777753)) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3539279) (lf 9463472261) (lf 9463472261)) (node (lf 122058542669966) (lf 94568469331996) (lf 122058542669966) (lf 122058542669966)) (node (lf 1564855) (lf 118756383326216) (lf 1564855) (lf 1564855)) (node (lf 1153045214564909264) (lf 118759604551736) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 24740957888523) (lf 954852741401444376) (lf 24740957888523) (lf 24740957888523)) (node (lf 128104447402121) (lf 963857187447881758) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 118756785979406) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 9002947964452679057476) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 117653516173379) (lf 1204243) (lf 1204243)) (node (lf 16308920467) (lf 810743595270570030) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726246480931749908) (lf 129752439291926) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16577781943)) (node (node (lf 118209782145171) (lf 6715326495137909162008) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542185) (lf 8265105220901695832128) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622509721) (lf 127557308317776) (lf 123709622509721) (lf 123709622509721)) (lf 3490077))) (node (node (node (lf 1543626759) (lf 3539291) (lf 1543626759) (lf 1543626759)) (node (lf 99517413531813) (lf 864776895597117468) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441922748) (lf 9002893888271801679880) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 118760544075846) (lf 1990819) (lf 1990819))) (node (node (lf 11611021453) (lf 86866250981406) (lf 11611021453) (lf 11611021453)) (node (lf 15772000427) (lf 8264952085320225423400) (lf 15772000427) (lf 15772000427)) (node (lf 15906611397) (lf 8707800029585975410702) (lf 15906611397) (lf 15906611397)) (node (lf 131407344877742) (lf 9445777909713082318918) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004465157) (lf 6346364587667236257808) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593222676) (lf 963865983540903982) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9002984002601856041108) (lf 108862657576996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140753462083774)) (node (node (lf 48932092846103) (lf 8264916047727113371672) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845495992488) (lf 117661971955796) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827027) (lf 140753327095916) (lf 1827027) (lf 1827027)) (lf 3260711))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 117658213859356) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026937276495052932) (lf 8707908112678497615880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676901) (lf 135254426697816) (lf 15906676901) (lf 15906676901))) (node (node (lf 81605370723237347941498886) (lf 11544059948) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1062952877763674276) (lf 7822203208151649861676) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465358) (lf 8560027921910960783380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1990771)) (node (node (lf 99516339626117) (lf 6346436645261274316816) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 963869282075738164) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 1622086) (lf 119311441748119) (lf 119311441748119)) (lf 3293443)) (node (node (lf 101715094446217) (lf 7822284261949826400280) (lf 101715094446217) (lf 101715094446217)) (node (lf 104466222563498) (lf 90169080578056) (lf 104466222563498) (lf 104466222563498)) (node (lf 1810589) (lf 8560262117887677497380) (lf 1810589) (lf 1810589)) (lf 3359031)))) (node (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 1302559) (lf 7822131141761518780444) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 91268592222216) (lf 4362592311) (lf 4362592311)) (node (lf 12987084341976316444752) (lf 9076680881059448520742) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 756688309476966532) (lf 819734300642795536) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 22542605918217) (lf 819741998834958366) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852101) (lf 8707836057283482812428) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 8781587028970692018232) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389073414974177288) (lf 963875879145463872) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1071961176664227982) (lf 94563235069996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 129752439291926) (lf 16309215443) (lf 16309215443)) (lf 134706416615604)) (node (node (lf 84023517546404981246148614) (lf 5829873772398985314328) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 8265105215404137693238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 129755526299716) (lf 53332287348809) (lf 53332287348809)) (lf 3490065))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 352291) (lf 95667980976156) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 134149546344456) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 135252279214136) (lf 1925349) (lf 1925349))) (node (node (lf 9887652990688889487364) (lf 878296495806578716) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 128105521160329) (lf 8265105202209998159902) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027415749) (lf 90169483231246) (lf 14027415749) (lf 14027415749)) (node (lf 893035) (lf 8707908145663846449220) (lf 893035) (lf 893035))) (node (node (lf 14161191059) (lf 14227767331) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579221) (lf 819750794525327406) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319301) (lf 7674674279463350894614) (lf 134704470319301) (lf 134704470319301)) (lf 8658002029)) (node (node (lf 6715326495144419672198) (lf 8264852997332330070040) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511025036863824265240) (lf 117653516173384) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311374647448) (lf 140751448047696) (lf 119311374647448) (lf 119311374647448)) (lf 3440927))) (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (node (lf 125906229469349) (lf 105563585773596) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 8560181037701221892104) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 134153707094086) (lf 7047258181) (lf 7047258181))) (node (node (lf 11611119757) (lf 963857187447791646) (lf 11611119757) (lf 11611119757)) (node (lf 1417261) (lf 8265006128515753967656) (lf 1417261) (lf 1417261)) (node (lf 990906280788394124) (lf 1212436) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8657952873) (lf 8781623070961850581072) (lf 8657952873) (lf 8657952873))) (node (node (lf 86321931657363) (lf 684626313029550096) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447589) (lf 116559910174766) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 140748495257636) (lf 65426915254343) (lf 65426915254343)) (lf 1056833)) (node (node (lf 48932092846089) (lf 7895990173451506008088) (lf 48932092846089) (lf 48932092846089)) (node (lf 516157) (lf 76974940848136) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 7231871364596804927524) (lf 1810525) (lf 1810525)) (lf 3309867))) (node (node (node (lf 22541666230281) (lf 3211639) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 756691604051656734) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023044231) (lf 9003074032256896827400) (lf 127008023044231) (lf 127008023044231)) (node (lf 9003074085041038983332) (lf 134155988795496) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96216999387271) (lf 11677319203) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062952877763625100) (lf 7084360466799689891884) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465225) (lf 129752305074196) (lf 5436465225) (lf 5436465225)) (lf 16577896691)) (node (node (lf 6641530511650192507012) (lf 6715389541134645952528) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 1008905279020580916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415255) (lf 1933420) (lf 135804250415255) (lf 135804250415255)) (lf 3449251)) (node (node (lf 828746454143238280) (lf 83568118792216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575901) (lf 107761266884616) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 101166210285606) (lf 6510338079) (lf 6510338079)) (lf 3211577)))) (node (node (node (node (lf 7158066364012550996100) (lf 3375433) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1288081174635470870) (lf 8264898035527627112476) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4228309023) (lf 7969741112153366380552) (lf 4228309023) (lf 4228309023)) (node (lf 123709890961617) (lf 9002947947960004640806) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 2885787659) (lf 13087408144) (lf 2885787659) (lf 2885787659)) (node (lf 57727112241161) (lf 864777994706092062) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166948361) (lf 82472901722126) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282128667113555558440) (lf 7674737355146901635140) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79724190736521) (lf 13087801408) (lf 79724190736521) (lf 79724190736521)) (node (lf 3691405331) (lf 954857684640317484) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 7231871356900223533078) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 87421443301511) (lf 702645109585575960) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 1008911876090298432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 118760544075846) (lf 53332287332377) (lf 53332287332377)) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 1400995) (lf 7896017197248293535772) (lf 1400995) (lf 1400995)) (node (lf 1441222253865320508) (lf 7305739390291907379208) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1925351) (lf 118760409858116) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 954852741669879836) (lf 95118293049483) (lf 95118293049483)) (node (lf 8560118005452542083208) (lf 774711500119310376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13624713357) (lf 118756785979406) (lf 13624713357) (lf 13624713357)) (node (lf 15906676909) (lf 8560226107782356140102) (lf 15906676909) (lf 15906676909))) (node (node (lf 945853788350218387) (lf 14362632278) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339638464533) (lf 100067235512366) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771141) (lf 8707754997987748134934) (lf 134704738771141) (lf 134704738771141)) (lf 1711431637323710524)) (node (node (lf 7896026205551489900678) (lf 92369177608216) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719529) (lf 14362001480) (lf 106115288719529) (lf 106115288719529)) (node (lf 761931) (lf 134154915053656) (lf 761931) (lf 761931)) (lf 3178789))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 10469572636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 7969930263337716285448) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 129756331606096) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789811215) (lf 1008913530189774888) (lf 43432789811215) (lf 43432789811215)) (node (lf 11068532865973856059428) (lf 954855485617061928) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1062970472298741900) (lf 114359142055956) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7315726417) (lf 8781713142954398154832) (lf 7315726417) (lf 7315726417))) (node (node (lf 117108525670547) (lf 6346382602065745772560) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 819754093462863924) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 108862791794726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17248813248)) (node (node (lf 10330573028832560988168) (lf 7896017195049270280216) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 417835) (lf 81372987424776) (lf 417835) (lf 417835)) (node (lf 761941) (lf 101166076067876) (lf 761941) (lf 761941)) (lf 3359023))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 7895981169550786134046) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 91268860657676) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 135255903092846) (lf 7449927751) (lf 7449927751))) (node (node (lf 6420178585566483398790) (lf 98961281540148) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11142112669538808283150) (lf 8264952087519248678956) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5436465169) (lf 7969822183543728963604) (lf 5436465169) (lf 5436465169)) (lf 16577880243)) (node (node (lf 7822230220957683957892) (lf 7822230214356251344912) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407757334) (lf 8265105214304626065460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068487) (lf 2097280) (lf 135804653068487) (lf 135804653068487)) (lf 3383707)) (node (node (lf 972878684850667656) (lf 1008889885857792024) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499765) (lf 127552476479496) (lf 499765) (lf 499765)) (node (lf 15101321431) (lf 118758396592166) (lf 15101321431) (lf 15101321431)) (lf 3473723))))))
set_option maxRecDepth 524288 in
private def p31121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21fc3d1448188be160434a84809fcf10cc3a84fe5809a35bc02580451f8a35622a1c5370a8617527f1c6f7071e1cd27f0c32d07dd3f7e19283969fbb00fc0be4fdb87f210fa3fbcfd30fed3f6600a81b89faf04cc0de47f990d61fe27eac5110ba921a634f8fd310d1206642888189fa7220c3e04fd18dee1cd23e3c68b1f9d1dce3b987c6908b21ac422483f814e04023d9c83f0f6511ee22f847a9f9f117c23e46998d221a641884fc588be3f123bec7bd0c261df442f4fbd9f7a1eca7e6c4eb1f971de43dc4fc99f4a22127e3c2910d261a5c3a84fc58d3211f27e1c697051d3f0611e82909e1317a47844fbf88223bca412c8251f7b224c4294fbb82e2057c00f4fb982b605ac00f4fb78c8e1c5a7dac2cb06293bce2f68ef29f6717ac2a54fb188be12027d7cf9f0c253eb61e58f7e9f57117c34c84809f53102c2274fa78a2215427d2c89310491e76435879c9f471bdc38a48179106205a7d0c699051d20ee449883a90571ea442a47798ef220aa3edc8890fb53e7e7958854907f224c44247778eee20fa7cec5ef1f37102c1094f99903221443e2484388123dca2d3c5a7102e220c4214f0b8bde3c2a7cbc7ed10fe1eaa7cac2cb1ec13e4e35686c09f231fb443f888a9f1f0b2c1884f8d8d121a827c5c2cb0d7e094c17746a98cca1c5c32086a08d4f1a9c31a86a89f133bfc4474f8781563e1635a8f729f0701dc5f94f819e9a1aec44686e910e31de44384f4d88023d327bfc40908913df61e584489ef70f1c3c24f79873e0fb418c4f7781a6084a7bac23f04820fba7b9c2cb05e53dc606d83189edf0f9c18c4f6d896a17527b5c3e706213da602c8095000e04027b3c06102013cf620b8f3c9ecb1de43ca81188fab20243d4c8890f511e5e3bf843a8ef71dec3cb47638ec61f541644f6387a235aa7b0c24f1ebf10341764f5d81fa08ba7adc13b04591fae44487ea9eb3118423185d49eaf100c2f18efc9eab143c2b14f5386a23d1a796cf2d0dd9362e35d8d8a9ea30504382854c9e9f1aec1714f4d8bc63d2e35d873c9e930c947a3c2cb081a0fba437c5e3040d1dfe79588088eeb100c35d86e910da21bc3bf8775104a221c39e85bd1e253d16207816504213d0e20682f29e83084c107840f02f93cfe1358d589e7b0c741bd4f3b878607fa79cc5e30e753cde0b682009e6b06841164f338cca1a82798c67108dd1f263df810791021f22082c105001a041a794c43b10231df440847e78efa1f9a430c76310c218ca792c087034a07fa3f1c8730fc53c8e35d86e89e1f2e341d18b708fbf224c3ef4f0d8266007a040c509131a2eec30e8f231e1e2eec312861d0bce1d4c7868aab086a08b404085bd0bf22efc0d181b50eba27e45c68ba10756110440487750f52221c39e873b0d761c1458e8f0b14be081c0a0814b177a1db6288854c81032eec284898d1e1e13cc30e876d1e1a2aac21a875d174208bc11680611256249c31285e70ea6020436186c90ea22d2c38f80fb1e4a1aec3688b1d05963cc456e8f29003e0c446ba81ab035a09fc35086390e693cc60c1807713f206845c68417075210fc403877f0fde0dec18d831d07de10345b84f2580de24ac49384f31e66007c7988f250e7a2b744438775101221bc22082a70dd93cce09d81330baa12dc25c854b1b2e36ec672852317793c96798873d110e1dd44048441087e0e8420b8b8d03420e4c79289f89e63178c2ef8a5f177a034c0b8820e9e4b202443784410dda0ec434d8b711e0f095415f4081931a3c3c5d08f0d155610d4117822d00c224ac493860b0bce1d4c7838f25169603ec0408417171a06840d589f9003e01dc56e8f291e5f1ba439e8f2d90de3cae44488869e531ad435d8b1d1e4f0b2c06a825105e102064c68ba10ea610fc4038809101a1dfc3ba87790f52221c3ca873b0e7a046435a86bb01013c964c68ba10ea6106421f8807101220343bf87750ef21f7c3d488870f2a0c1439d873d02320b1c35a808180422c740408f0b040e297a786c7531e191db65dd898d0eda3c8e06d80df155610d4117476d8ea61db45558f0d8bfa3c34790c41b1e3f10fc78ec2211e37201c78cc8930f651eee42e87ba8edb263421a822f045a1db47864f1781560bca78ac44907ca0e5a789c5bf09dd3c461e28785880e11223b6c0611256249c3a9811b0f261e543ba8779110e2034220843f0742106420b8b4b171a03ec0d081ab003e27e41da83b115ba2dc419282550eda1cf439c85e30e0a297c20783608edb1ad435d8b1d059616a620682ee810302ac41287ef0f66263408684ef044213c42578aab09ba10d411685d5045e35cc09d80610306013403781411256249c29281d3177a16a44fc846d0a22211410081a1003e2efc3b683a1171a03ec2ab878506fe2d2c13580809e1f179c2018b1d1e16101452f4f078bce178c52f8f0b163a1aec20187530dd23c1c786c75d17413c2e06b8f098822084a783c5bf0b7a21b4438877f0ef2209440684ef087e036c06f8415045e2aaa782c5f50bee2aca781c4191e030fdc21f80b3101e082477fc77b0f5d3bf605982091df7046477cc7a911121e4a77bc4fb1deb17d43094ef382ce0842221c6470c7e08b40d181a10e69110622183d708813bc62ee83f7040d3bbe2fb8eed8836087a30bc6c90dd5185630b85bd0c293bae1d584170881) (ReplayFast.packedGroup 6 0x1a4c146479d8f3a000a432c68b1f6106062ee81808df33d6437c458b8d1e162a431c4011df9217611e8fc690b7100c7a7485180ce42ca427c45d20c5213602b909c839f10dc0e7484b8bde3dda126c233049911a622a846890930e8c79e4279846a09e2139c23504e509d611a8274902710c47ae447588ae11d2233c49d08cd1ef640987bc8f63204c3d8479990261e623fec85d0ff920b642e885a900b217441647a590ba1e923b8c8050ee11dbe428876e904321cc410479590e61e523f6c87f0fd91fa644487e88ed722243b547ff91261ffa3f7c8930fdd0c8e4358322908f21ac43d44b190f212c23b0c8810ec118ce43286329047218c31945c7909e171a400c84b0b8d1ffe42385c68ffb21342e347e99092171a258c82309610f8640083e08faf1ffc1f0476b8ffa0f82191c7e906450b263eb82c880071dac00147698ed2000a3b0c76100051dbe3b780028ee31dc400150bf8c8e1b0285ec69108f1415e2d59056a0e3015c838439d88be0e721b4c45f06d1411611d904484971974125456f88c615ba7fac5fd1fe9400e1519002a17710947bf42d5847e0b52146c23d05190a2e11e828a84cf08ec133426584760992130c23b04c1098e11d8262851308f4144433184820cc228ec4630a39097e11d825e9e73101479c4fc380ce3f0a7fcc42f1ff1416e1f683eb072d416628885828d3f066400f42f781e2007a13bc67b046a1a7c13b42f185e20f9c17b41c980a608d40e4905920b542e634a8fce88cf00ac23350b780be42d63488fce9e9310ac7a447af8f5e0f8442e8800a16704cc85947d3900a1f4a859c3930379414e1c083ee90cf1a3c35686508d3f219c34f4fc3847a0e4c7e1504d8bde41322bfc23d0afd20ce34a90528caf2224419446788aa195c2334fab8faa10e237cc6f90baa04ec28e406b80d63eaa821c1370ba915162a29042a16308d417e8274a15f08d413b429180ce08f41c98290a15b028c2ea507d80ca3ec22bfc69720f9072609881c9032d15e62bf8578a15714d42ea50a98bd6153223ec45f00be11f2853c59d14091e2e440878aa11707b484550738cce41ca852c6010c5941ce2a090728ff7224c3fd83e0a1471a2c82850a1881a0d9a84fc6470d9d42761b69070a13707c484cc0310125420e2148f109f4308f47d045538e4a420c3e9454f8a9e172c2a9446f88ba11ba84bc5ed041d425635190938c6e1b3a848c5d30ba2160a847c3ed061d42361f3830ea11715dc1c781baa04708d481150898262065a843c38307dd421626884bf0ba915e62bc85d4a107201443e428f847a0a3a43ac88110e9420611a804b20471a0c811507f88660fba83ec38d051d41ee35686ce9faf07947eb507388ba41ca83cc7a90f6941de11a868306ea09da83ac6650e3541ce01f846ea0e308d43428276a0df10d4836c609045941ae00280130ce214fc23750698e6a1a3c7f4458b8d9619422c4c5890b9e162a7e2c06b1f89419e2d690658a22161a831c6f70ce21942233c52308cd3cc6338853f202d1e1e22e8f3088ff21443c3439d8d2a017c23f439b87360fa41ce46a58cca1a92801c233200541862148f7a8f9b03b43e6878f90f21e3a82fc009000a06da82ec0050371416e33d805304ed11e622f8478a0b31f3c3cfc86b0f3d0da6032847c86cb0da41f28364a0af17942ff86289f4301ac7d050558346181c2c350538ae611e2828c6670d41075e2e481d3885e1d320dfc1bf19b2074c6c341bf83a2075c67041bb837e003c0dd41cf875e073a5f7cbef20a235541508d88a0a30a941538d4a97df2ffc5fa82a317dd343611d803904bd335620d85f71ff5073e4f183b516d1071e0e78ce11b0e071c68941cf9a1a33640e78cd49a1b07540e48d0ca09f04cc0bb471d8e1e29aa38cc71d0c721c62826c01501823d02825c88d0fbb21cc3ee50498c0218a2823c2c70609411633a8266a08714e42ea488789fe1dd23f0c305110e22243f050418142036281fc6f70e2d40f61f183898c0608ba1c2c389070a0fba81dc42b072940e609981b8849708cc01382dd049540de0508102a06b028407f50339eea0fbc37f8330a063397c73086d11cb9404e1f0901311093d6e7ad85d4a05f057c81742918d2e0a42318c4251f6918be31885c90c5d200e1f0881310051fce43f87f2a05f17b4108502d8c0618a2815c5130e0540a60508100a04f08fc166801ea04b3c441e58176a0470dbc13b5021884a112280fc32507dd220e01f81788f8308f434986508f03041c3c0456f827615bc28e47838f82220c3c14867820e219a80ec00f002a040280dc2cb061d406627d850712e514a6294888b106b21fc41a501788ba00d423750158d0e1a8a809c8930ff5404620c843aa01f0fe439c481d91022072806cd491aea0a646ac500b8466092a804c05b0125401e1ff8738a00b1a1c35046f98df21752801c33f0cb200a412650018596029407f4fff886a08b27fec609086a1d3a79ac42d1e693fee7f786109ff31814398874c9fef107c0c4821e9feb108407582209fe710647ed4ff18c263fbe21f8fed90b621744074fe98c023fa27f5c5d90b3a18327f4c75d0ecf10a43a744538eee1eda0c0c6110a4a081a0bdc17b00120602228c23b006619cc1ad82b104c9026e22983e308a1026604d800501311d9600187670ec9120603484808f47)) (q (ReplayFast.packedGroup 6 0x55292ac4c505e5494e3448750a4a31a2c3504fb79f6e1b023e0c6ad0f81493e12c82eca49b1a1c828524b8bee486a844c049038a4222924c3f7248f106c21e524583160872921c35b04c149060b683c903f948fe2ce898ca47b1fcc40546af8d5e175291dc23f047a0c3a91cc5ed014e175291bc5dd22c548d60d681b3003d48ce2168607036a08b238dc6410c6a1c6a918c5dd243148be21681a1045148b630381a3045548ae27588418ef22102914c607034608b2913c42d036208a2912c5dd243220ac308522389fa17d4910c5dd243220ac309521f81be13f41108fbd0c291e663cc885ea43b034c10a521b84420b967de861085c30b941ec82e0a41b16b49065219880202cc10452178a161362754cea918c2122475f519f8eae467a7c8c50f0b2a14b26f9c16506c9377660a8df3053e37721a7cf91069d48561ef834c862f18143a64313862e0fac189521382ce425a8f3c40f23cd484604782c2a41f143c3ff519fa33e1cf28f6c73123d93a1638c8e84a41b059c2a5520b8856416e13d905b062148268cf91baa40f19a4133520588661d3a901c5e91e894806066820ea3ff17fc2d78628a3fb10a43ae91f0a3f71a5c1454fc19f8204aa8fcc429089147de0ab91f58a3204fa8f9c4251ef9262e27d898aa32b102c871444d8bd2102c10884290eba18048ca844ca3e3101c1e3844ca3df018c1444305858e03ac18251c1a382222a8f6c1a9073147ae300862aa3d318143b351e782ca08323f3c3050fce13ba8bbc14122ed47962128f7aa2530b1c89451e3826e478637e851ca3bf101c22651dd880e455a852c75d2149476e3fd87d905bd47668e98304a3af019c14451d58cde09828e9c7bb0fc9474613582fea39f3e441a451458bca45128e6c24505be0f7c1a451cb87ce0f8c1f2827b23930c443a083968dcb0b1c442888d0fbe1f74438830105be0a6437251c7819a3e728e2c2c705c5470e387915ea38320d42964283850640ea8dfc76f104546f6044812ca1c7108c87151bb87fe1c3c39d51b9877e11228dbc411019608340ab81630106023c8139186a36b14248d9c5e70c5146b606391aca3630ebc21d51af849e0d7a8d6c0bb003d46ae12782b8a3530c941b151a78ba2136a8d2c4b509b6468e26b91a18cda11ba8cfc7fd111d467621d919b8efe1cf28ccc0cf0259465e0c181f8a32b07cc3155193863a457e1ff915f0e754646349828a998b04146625189882246228c7c515027d463614b8e00a3170a0c07b830e90731ec441c51898bd244f28c3c0cb041a0bcc1768163230146162fe80eb0445460e17691818cde09928bfc4050bc61ad439e517d849e0d828bdc40922ad45e62888584a2ef1c141b1517584d60de28b9c5ff0b5e18aa8b8c16d06c545be031801ea2db1f8c3fa516b911e20b43064fcb9f9613ba8b4c6031e69453e218914ea2cf1a5423c515b8812456a8b2c6b505e5458e0a48206a2c341e4103515f9f220d2a8aec44907d60bba105c0ab0415456e214875d089d427e834868f213d45660b98210a1af101c86b5157884a113a8aac425062914ce29985d4a2a717a48315151863a1fea8a2c5ff2289453e07c8388a29b16c42f2862aa2970f2c04d51498eba451e2148fa8a28b16ac315514381f20c523f3c7e7105d450634a847ca27f19cc130513d8196084a3c2c42307721e1212fc03d04bd44ee13d830e9a431de42754c1b8cd209825f5c5e91f352f9e2f4821292a301a423d40558f2a1ee2026c04d12a2015c02a8be692a3013460d805317d50136024804b009a34824a6c95912a203ac4a651398cd244de0198262a26b197c1a087f6a2671b3c31b86a09e1b018478646858d0a09d2898c13506613f060318fc08faf0c143f187d6a25f18043a6512d80ca42d2435c06310d544ae2058448a2531fec3ec82e2a23b190484f46758cea4472893c607045d44960028264a247019c1c5828ea24320f42af511f88463dea358c6b105a94476020846ea23715c42b585d4a23312dc2ea4547807e151a88bc35904c9197e1a0865ea22b01a43e3465f8cbe0932889c4b30d6544461928398a21f1a2c1b447f78fee0eda886c7610f1202da885c1eb201144261b68ad4805700ac19f824ca15f014c1b690aea20f19cc13251058b92161a881c40d1ee544060ce813ea1ff109478850fd8b9e18a287dc2b7012d43e601982f0a1ef19d413250f588121124879c3eb05e543c601a8094a1df19d413150ed80b607a404850eb8066097a874c05f0f8d439e0b290e5881e17bc10844df8ebe11143a844d989b2173426f5039932626542c889909f830c343498fc085ef04cc17b903890d70c3443550ab8a361bfc09f453d8a7a42aa871c3c108914386211844aa1bf18443f48854a1bb0c941af50db85a6194286cc55b0e49435e214844ea1ab109c22750d38d0e433a868c5ef20c5433e33186a2a19b10bc1f750cb87ce084a864c3830379431e3488fb0a18b10d4861c609045d43062f384d4a167058409f509d87c60e7a3c7c78f01dd418e20582109bbf0c9c09f487390e6377a7e3c5ef041d1e3e3c787689ef317ac7bbc54b1ebb174c26b4f4f8c0608aa2a3c5470f0d3cf602f847a90cb017c4324efd896a02a2449c42b1ef122263b787d091033c6410f487f8cc61a8243dc0b9003d21e62f4820e90e7379414e8dd290d7) (ReplayFast.packedGroup 6 0x359414e829b17fd35966b282a717e14f7e6dd8dbd0da236e2344c6890e6a18e435153dd8fde1e9a9edc3ad14154f66206825902de0d7a9ebc05b03794f568c891fb0e954f4e18a830f0d264f4602e828e88eb1b2423a52db886e4b6a9d3c433274d4f3e03b8ae2a79b149439d50eda0be43b27aac5951ea94f2e0c18230a79306d41cc53c783120dea9e2c4731c9d05ce2f68172a787037408d53c180ee2ba29dfc4f902354ef620b83ab08794eee0c48d0aa62f21bc79c8141262d4ee606f85fd00a94cd6304843526694ede1fc873aa76b1cc43a853b1a7620fba9d9ca0b076a2ba29d8c60926914ebe0b68364a75b093c17853ab877a49a29d4c6cd1fcd4e9e36686cb263d4e9627f92d701be3d929d1c5fb1e414dce5ae937315754e860598c80a73f41e496b539d84aa0d7a9cdc25506c94e6621986cd06224e5e34b92cc852318248c8829125994e5606e8f20a7270fac17a539184f649da9c7c0dd06e54e3656480dd14f14e2e0f6822c9503106c96b4a1995024a8c50c5389a546292a9c3c5cb0ba613729b7c16d064e4dba9c2c24126454e0e7c49274a2073cac3d485e324ea1cf405586b52205469e2e491a6a7030b3c1f743739e321f7c1b987fa8ef71dec08d469f833e1a7a9bfc05901294df635d82c705bd4c6606b9318a6f74cfc4375379849e0bd29bbcab126eb042c9b44f659eca1ee29b9d3591fea2f1a9b8caf3254a28d29a9d35316114dbe0cc918ea6db13e423984eaa6d708040fd805b01294da60828ca4a6cf178c39e5365884208829b1c3271e8d4d862f1840526ae081a9afc58f03fd4cae07e932aa6bb1d7c93c535b8e620e6290ec16f24394d6606e842125854d5e7c48f38a6ab1f743d65353a54a292a9a8c22f01424bb29a7c06705194d363048f34a6972f4c2ca8bd0a69308bc05292eca68f1c541b152ef881a4bbc1f7534582ba05bc00f534395362e442fe8a9b261a08829a0cb9b0756282a99fc7d5087d4cf678d843ea6770d94877854ea673106420d8a8aa66f1ab4177485d896a4bb2148c29110ba018c25e533590ba018c86150938c6a424a999c2c507dd4cc659692a314e1436e1f683e721b54cbe27f811a940f281c0ca89b6a65b0fb41f38360a65703ec00f5329845a3d6c0de532793ce2e5c0c58a9aa64b1d7c6bf47a58f4a203a991c327003d4c8635f825b05dd4c7e2068f471eea0ca432851d99fea10848ec437385fe0dcc10d528980ba4a2298ecf890e794c6e78c8220a63317bc10a53178e0a0d9a963c72f258d45662f7840f22b2212c1088813209a4c560ae801e8ef71dec407531386224c2418a5311896612d416a530f9b5e354414c8d60a1b73dd486d83eea61b2e4406f8a9aa617036c8618ab08aff018c2bf530980c60a3a983c7d508814c166408d71021e3292981c11319014c061f7835105d94bfe19483eea5fb065410d52fb8c7218d439a529fa53e0d9a97ccf1925ed4b4620692d095632ac45a880df15154bde5ae8bcb1fea2aea97ac07714152ac606e80e115614bce92d8ff6a5e30b3408152ef859a4bb6116822f00c2040a975cf1b08714ba600a81bc8f931f2412652e78dfa1942972c05909794b8e96d8bb2a5c317bc10984cd1ae14b7e1358bf31ab24b7602e82889ea70b2c2068f5305d94b6e3af92d4a5b3029416a52d781be17f411052d58eae35fa969c25905e14b4617792cf86a20fba966c609086a1d42965c6bb1aed05ce0b98214a5931b3432852c78e561942946c5ed2519444e1679112a58b105c3cb52c38bf60882960c41b04414afe2fe92bd81be3c8295dc41101ae0bca95cc6cb22254ade408843ea56b10b41f752b3859e1aca958c40f22b14abe0ca85fb043d4ab62e984d4a55710340b980d704294aa612b82c2a54f0b4489d52a58bc64862951cf4d0bc63e2490c52a1876a110294fc3ed05e90d561aa82f4a53b05942078214a537103c108529985960bba8dbd287236d487e2fa921ea09b001c82651ed885e47b2906c511241949162fd9244a2c70ff48b1517d881a45f2864c13921910c8e11c8322859308dc1644763846e1d8a258c459096149d620292748d0b015c34252438ce6490a8ddc5df237544f6208913ca2b317b48ac483388be20ca94bc42707114a563cb9006a527102c77942eb8cde0baa877c04121dd44e615a9138a08b0104822486788521d9c433874ca523109c914528f88661b3413f8f8ea51b084410980a11f7545de20285e30f523cac10391771e714a2e2ef814b080a081a81dc27b2075074e30081d2a513016418952878196479a942c0cd24254a0e3af8ffca50317cc2ee8610a4ff0fac1f182ee80ab088402a811aa4fb103c779479d813a00943ce527b8bf6062c10f513b885644ea93cc609086a1d3293bc1a1085a0e528b7c311062a02848b752758bc60822939c03f0a8a4682267c5ef042512f621a822885d700e4175826686ff12f426785d486fb0dfc1ed837ca45717e4287922b0ac149c60028fce84ef0db413b526f80c20422805c02d0cc2402a4a9c68b10fd00ae330802a9297252c4a9814b12c1252e0a9814d129549b6349907a9f5f1d547d7873ca4d71a443675269835207ea933c68f0d9d499601b80d8a4c7019c1c58288a4c316bc23c525f800a042292ec5e3080a1cf292dcf1b087949663ee880ca4af03dc367479d8f3a))) (q (q (ReplayFast.packedGroup 6 0x2d9a9d3c42508954b8e7cb834aa5c3223c77f9162812300240078090a593131c6c04ac982222fca4ffc3f505bd279e36592c891eb0fd4171426f87922b2208ac00502f1004e97189e704de431406d93a70026042c20383c7078a2cb408a88f517e627fc35d84ff25c235da9d0c431089d4c3603c811aa1db11b40ba8fb291eb10c447a505f8bd613742e98550977313fc2828bb894cb29943ab92a291eb23d407e805b04512c2664f803306bd279e971878513ce4b8a525d05f0125279e9d383c5078e101c009810b165a43b44f38bf3149623d402c930d1949292e4f38bf30216292c58493a0a1db0f1c1e28abb15d2282c085818900ee342c8768bf294332a943ab8a18a6834d045d953a7a5c609bc9cfc407204127fe9e789fea73b0b440608efc85b70b6c39c539b816630645e553918cd219941b251238bfa037c27f9122956f06340c48ab6a71f191c31f8734a6ef1e8c3db411594162cb453880b327820452985c25d06c90c263a08308a47708fc11e83109fab412c39c4f658c0a1d42651c1012475327e1af937104c50c2618483969833037c27f8f6515352e4631f86c0967b06c40d5801e95e71a4c033830e95930c949c84a9b883e4b5a349c315061e0a46349828e84df09bc14883b925c52a2e6bf8a358eae2eca148c29125c50dce2f58fd485234ddc7ce84070852004c13783c5089e1d4c9bb8c81078e327c60c8373218a036c51a8f3f17220a421b9d30b06e528d65798a3515922cf21b9c10b1516041454d8ca3083a09ac1b9537782164ddc304843526a14e36002810295932b244ec46b1814a1ac2584d3eb005e003406c49e793ce01dc5694291884e2c2456182911e7d4dce06d93caa6d32f94049521d8bde103c90e535b8a32175298ac40f02de4e7296dc3f5087d4716134839484df4da4137875e83b705040ed4ab18f460772137c26f081e10a47ba8ab10c124e24487884ba562103c2f790e71096413498a4ab1a5b6100c5ae82c708524da43a9826f081e1aec55887d9110a471439e80ab0bbe05cc5e84ab1957610845588f19271e1fec10d937317360c6c0c1935aa62b4c5494d53898bde3d629b8c35f0ce60d8a9b4c09b25c54d5e20182e326ab412c39f52b5864a4ad2988c2c723b1330e98883ee996f330c16e8cb6a6a74d54171532f84d20e5a8dfc169273509be5388b5d265e4b6a136c26f04da46fa997c2c701664a943d687dd10b54c863bf843ea63f1dfc79c531b864a4f22564c07715914c5e213822ea5eb17ac26a52f18f561e8c0ed52ef8c0e06d411851d98d924762972d35725494b6e0098b2c9843109c7bd4c19a7122c22604c2a31c012cf60598114851b0a341cc4a79983230241518c2086e72b0c50f8a7908060b1c1b992a495172cf4545937116a2107c9cf52d18b92152a5c8c0b3143d2a6e9a98a9b17221e9c21085fd263535963d687dd05c10dce1b987a69ab735945fa8d5b053e3622929c6091eb146363439252a1871f5421e4ef99df204726f2c5e121852b8e5718dd39bca46346184ae395c60a7c1528dd2a247107c02a51038bc20fdc861c14b040d0a0e0d28282a06b4ecc5d9500181ba4da2605cc3b1c120a5c6f54ae398160a6460b4631a7b62e6a009d2db002610a45d94287880a21ba009c01325c506de06f932e80334b5c5d2401395c6400400c81b70216004c34982870c6240a47a94013836e40041dc83c500320b2c14793130026430c9d34ae3836e006480083c507720f1c165810b15d22b8c143903525ea2fca81ac40d27d640d2571d123261208a200cc40d0032113a46fc48718a5006680083b9078a237c3a981b705960c3c7c7840d02161b2c366801900262b8c98f825b201a433c1774ae39e162b8a861c40d26412b8e53c8ad3143e2b8c20f840525ae440c3da401985961034080902900320bb412d93a691bf3c4446f5037880a440a81ad24f0121237e80081b705963e3c9cc8f4725a20d44867900d11bd400685d81b69f070c941ca48df8596103446f9321274d06de96d93e3036e2ecc64fc3c7078a0ee414491ef00ce0a445cd8a0b15622aec0c48c9e97cb016c97241b7a5b606dc5d94227880a4c5a0dbd3e3044e06dc1dc83c5078e2f9481b8f8300b232949c680dd1e7e2a6a5f2c05b00c2430a0dbc40d07720f141e3810b036e4bbc5f282ed05e2400481a9037967a27649dd8a8aa06b4fb465290d3201a4e325f2c10b206a4fac81b8ac9167a2764545807703122f92977c3c7078a0ee40db810b04b202449778f839f0626f456993bb14f106de085905f036e024400a80ff21874bbc81bcf83271a3292113c2270c12243a7c1cf3f1f06279a487c22d00c208ba47ac09127d600c41064227881a042c11388f5045240dc97882ec91eb089c9f183c507720f1c47a8d5917e6352414b8ae891eb1034085809127d6002417681bd0c0e4d22113c90f27c60f141dc88f5081a09641ac83ef204e089c09f85cf0459089e11390c2a7db356465282fd1af14bbe5648f8313b1089e113810b25de243e9f183b9081a0f1c08583ed064e0d44176890f206f40dc114490f821606f4303935091eb23d44878f3f11bd4fae0178090a7d31c541b053e780b606da9f2d01524a61a8a9f1d2db081a11245d952ab805e024a34bc5ed25550a3634b806305194f8628e85d4822b49d477c81149acb) (ReplayFast.packedGroup 6 0x50ee2c88baca43717dc20d921aa6e328242cb89f8a68f0d8c37b9371268d50e62cc859f179d50de3bd8440a5d300349745435801e00140bf42fb88420beaa19c08f02554d9e210927aa64f0b1c18052e1a1de475468684d89bd709146f54cf7880a1ea4795927526ce02ac67b42fb9e321fbc3fd821b05f60dda8a3c5e325c23d32545cd0d04be08321c0c3ef07020c3a00cc0191515281e50393268033451c00c47f3883e1fcaa18c6631f254dd61fc9374a85f1b3439a46738ce61c5aa16c6f70e2e18d47e8520d8bda4832a15c5ed04254ece03081b8956f04e41f74a07956e281a569d3b315a62b3c1d18ad681a303440b1820c87230e3c1e84139872204e2424c4171091006600c8a8aa85332045f9810d19494e36003938ca84f07a41164019803a0062080c007000a0402973cf5925ce1752a12c6a1057548163029204827304e437f54238792095404682b88dff1bfc1984019802600645c14d658f6a2a6a00ccb2d0032359453854098bde058ca04533183364cc2a10c3f9074646ec3bf9010a83f0f0404d51df878a477aa0ec1a700b207fa98cc41126314fd60c493f49acb091435d8d64a8370ebc5d95419853e3822a0bc0dd00a929a60a48a68a82b181c832513fa27e475468690452827097c82f5411829633a239cc3fb05b20d0419a8738a81f09146a44fb7863a3edaa04c0d3041d500e1fc873ca7fb174442e47f38f6e1fcc9e353ef858e0fec3b553c7863a0e9c9e353cf87fe1cfa1a5c3a706954e6e068821486771f6c3b5833b05bd4cbe3da87b90ed61f8c18d932f05fd435620590d4a6eb1d5c790472387624c1c8b1401980321c8a97cc2512821328e00b8011194521be9f7886ea5ef094c17852e38966499a424c3a3109147162f5850b09b5006600c875e8e474b543914fb787fa3eda8a8cd771af21b446ba4fb7a5c64faa07fc017002203fa7cbc3df0636471417f4015802a003c081472380322eca09ac8470e45007621493fc8033006409a801d15d229c478a842927fa10243a993cf1e322aec5cd841f281d3c562149402803b006409a8ae90852102416583ef1eea004c1028f15003a1d4c538801317060b2c7db83ef0636502200ec01d05964e647fe92790d961bfc7c586509e2b10241df940d27361d0478a47af874e0dea09acae90032504c09a8a7087c317ac2ea84bf0aa104d609a83e100262ccc54980dd26e90f8609a840908521ebc1e5844b0ea62d7420284091f2e49d443780ab15760f8497b47af885210247cb927501561eba7cbd2f90f4d33de35a82f08f5f3edc2f187ae90cf10748a8413580262e0c2048205026a219a37dc6fb0e2d28667cb916290cf178c20484291f6e1ebe43382c507fa2d745058b9b22c6107418e87ae90cf178c17683ef04860c6c50582ef87fa05249dd9162826b02ac93a87ab0fda02ac0098b5d026a0b1450c4135885210241f7801d06363edc1fe8f750c12282c5cd8149083a0bbc1a581350ea61cdc93c8cf70dfe1afc4334a1987fa2e6c20e8a18a82710a4a01801887c310841f050678e62419aa08c0d505d90bbe1f7831b05dd503e96b8bcaa7f72ecc9fd8b9a865b0cb41cb4349863a0d22a06c27b08563e3a28dc51b0e05502e19783ee803b193400e8330a2bf1c3c2ef814d22bd5026505814905dd46e621191b8a2cb0b148b24a69829a29a2a03d3eb1f1246eaa02c3b12186458a999c23b047a0aea971c15325c53df612880d505e108162138f7c826b02ac01b820502ee1e9c09a93330ff5500e20491b8a8030cac1cc42ef87fa178c177886ea7ff109c9fec409089d4fee1d18b8286f3115c1bc53f981be49129fbc14919ad4ed621793b4a737108c1df844aa6871b2427752ef901a10fa532c42d25dd28665cd8a0b02920c743d7820491133c6c957430984f644ec18983ed06110de602b88890d09006600c8a7085c70de489d4019965a0b8c00c8437254a1e9c78c8a1908364b5c532401985c6006495287ad0fba1e9c78c80b315764e6c9a183dd10b54fd620f87ef1e320ddc10d8aa584d2036c187401985c60064574437987da40ea00cd2a50f5a1f743d38f1901660de4552885b07ba00621bcc3bf06f12ac655887aa868710141a15331865640ea171c2e3146a4cc29f9c3ef0d630c2c35853f1877e026a78ac27b084e3c52171c2e315d14f067fe927924ef110c9334771828a053c3b842e385c60de61bc809a9f6f282c1d38b9a8e73200c448873885c7004c5c182e314e11b9e3358fb685c70e841e583bf165a0de41718a0a86f31d4c99842e39ffa49e4361871f254a1eb443887dd0f2a1e9c3f780b308062e6c5e5831d0d7613fc9e082e30dce047412183dd0d3601bc1bc826905790a3691781a1051a49da183c66f060d1eee3348264860f00cc1324303860e0f7418143e1880a178c3da87bb1e561cf479c86b5067a0bcc16283e0a47b19a417843438f523cac43783431e712126424923d08714fbe1a28f38a7d70ff42f08153040d4f8e20b843c9f0f10142f187a91e563e1a1a3c03102ed0bbe3d587b10fda22441a3873d04861ad417752af883e4aba9edc6350e2d4f3e20285e30f4e22147c3d2751f0e1cf29e5c19906614f061ff93c1254935960598d6525494f263d48206a1ef010487b53c182924eee3d587ed068d4ece9d98b61075e2e1a9d9c3a50752)) (q (ReplayFast.packedGroup 6 0x127c75154e78c0a1752829c4850922312a63dc75508c524f624e8c56917b364c6cf848917f922de2fb841f18f51936a6b88b68c431d046e645f1886208ba293c4fb1179118e49585270be2118423194ed0c9a186c31085d48c9b117ca7a8dac8be317c422f8dab29f21214a778dc08be3414c22f845d1b36363c24594e71b25149e293845d1ad9149e49594f50a4e121c6ba45279256117ca7e94f51b4212746cf863b08c2193429387050e2a14cc2f894951291149e495845f29fa53d46d0849d1292185442a87a90a4e49d449e80ab29e553f649594f529f7117c22e94fb1b1e12346ca54fb890612646d054f988be11746cd84831b5553de0a58ce0a9eb190c31d86a091bf128446f54f388c2117423185eb0aa213740a086b51f133e2414351af864a10348d74eed8bf63bb2a78c23704721daaa5cc421297153bea6d94e71b6d53a619283b922ed414ea74905329db18743118f58a9d7050414354e988ba3642a73c6210c363d62a72c7ab106a14aaa71c407089d3e267c4925c8a4f1ea479582870a4e3ce2a70c70529bf05049b054dd8c023d62a6dc6190c3e3d629c1d38324b9414e22e8d9a9cdf174c97a4d2d9cde15746964387870e414aa6cc10d00fd4b4628892d122f1455e2059156a8e7180c3154e8f9d1e51caa6bc4030d76176c39e54d3806a1e1a6d6d4d31b7236b42468d9ea9ab2ae42c98ab49b531a7453d4d199a32343c2ad8da89a3315642ab8d189b33366466d852119cd366629285231b31534ea698daf09223672a69c4a309163682a68c5e50c51533e6ba82a31ad55336300850aa9972ba434e8bc0a993215477b54c7810218aaa62c4050f2e497288bc03d222d420614d908086f308d41bc54c3846a1bc41ba86330fa609e2787cf0f1741530609981e7037952fe2d78f3ca97b15d44a842ab80ba0aac04a42a980ba00cc15480949ebb17ac7ae8550a977052c5588de4a973141c06e94b2a96f106c2fb8ff0a62303ac98854b588061aec7d754b38bee176c3aa9444a96317dc7d754af81be13f4a2341819012203c3d48f2b105a060479c54a382960a1c41594a2a95b180c213822c9e8f10347a393810d9d52ae06684d8a953016404954a786823abaa52d14f0d9d4cfe99f8ef0a947164494054a18bce18aaa4fcc29090a30aaa4ec5eb0a9104560078114a2c3178c2029160a937033c1784f99805a197c7cc8468a93320ac307529587e61aec94a54978312107c172476d8bca16ac3b6529f881a093c94f54958bc618347cf8f38a0f30a1c83c821ea4f7458c83c927aa2e30c941de9170a9271024871549188621824862822d03324caaa47c3f90d76466c96d548d8bba25a2a45c4330e95522634584789f9703ac7e551d981d647628e0d1bb0e1e4702998c3fd040d3a3e74784a1092a38ea892c28b051218d489252fd9022110295cc41f25f948de1e19330a37f0f248df42d385a64ae228dc3fd246d0cbe197851aa477008c6a8516fa47645ba8cfc3f9233d47361fd91cca30f10448c342f780c20bda7d7c5db1f5d51fe1fb947ea90f27442cc8b2aa14f168c853548588061ceaa41c401041152060cd813ea8ff430c1044e2382b2388aa3ecc2d052e37f2a33c66728cd51ee3d4928aa87b0374a1e5479883649ea78bd17724ea0fb478b470386521c44381536581ba4d92a3bc325038131ee63d8612987b30f42438c3e9d1f39042448e509d173a2c2448e8ea8eb202421d4c499d423122a32c3f71fe13126624946518d151ce6188c29090e30aaa38c5d30b9a1532a37c401040d51b61f483e306c151ae7f6844082f304dc0bc432780120c9c0b08c9e82e7103c0b94f1d8a2a3c72a34cbf31aea0a7c6ac4ded865237b2a33c03b08dd3ac61fb82089d433a8475884891d8951962438c549d4312542508ea0a8c748945084e238a32388aa30c66708dd27bea3089ef0b322ea2a30c59f0b2227c2a2dc04128b5517e55a859115715106207938506c60d8411d9344a6e30fe492352cf83060b92880c5f70efa0872866c0c9003d42ce192902b885e0e5278ec32721653b4e33791369c470c9c8804e0f883610fa6f7c71306c137b6388902a8a774dc42cc85a3177d14ce29d85329bb74b3421a84810459317e75e8ed3092a317a6ecc42f0ea12f561f483e306cd0cb61d0843c82272a9ca208a7a822310bc395832c821f044c0878c83021a2fea087c10f02222f526eac05f0066025263dcfbd043d044e6568c7b02262f6a564cca5159235c2172c5f705ca087a60fc41b1e39304e019937e981b0d5c9674a79864a433213bc05304ed0a9e0f1822c85430a841538c0d05320a9453c42a785420a9c14e8a78981b303414f8dd48543304c60f8295054229e260fce0f052e310a609cded1bb60a6c6094c119bde304414c82a5183d3046608829f1bb137be6f78c69052e388aa2ec6710e29516e206803b007e4a7aa2cd43914121644502545787da0f9c1b353039ae24c0c5f9543ba8762ec2a2ac6410a39514e2cf85a317794c8e7ba932307dd514602f812aa89f1dfc220523fa47e2642a26c60b2071512e32086350e294fa611d824127d14c861fc9321276d512606684cea7d3193c31e93e89927324c6f1c2dd1bc5511e2fb841b288b184c7de8220a8872eb42ce8ba0a8830ea454e543f93ea167c5d6543d8842492a8bac41d22e9) (q (ReplayFast.packedGroup 6 0x22e2479c3fd280922a647983a7074622a2479c8a5075623f2468c23d048240aa465c8d11196037c47947f7867e400c0ea87f69103201c2de88809fdb3fb422048d181ba03844684c1f983e1102acfcd772b3b0b746a447af863a1eba7dbc3a31f6d566e1f983af0871566604682510571565e99590c4931714044c5559584f63f7a3e0c3150f820c3aac9c4fb1f5d56467d09252ab1f046c3cc8612988b414c6224ab195620a1a92dd25b043d55e600680052af156360b6876cab17177c3f455898c06551aac3c431071156162fc84f92b0711cc278558183161664172557f886203e4114550b8c12542aabec4312ab955ee78d8ff4aaf3180c34f80f5045555de3328fa2aaeb166430855738d863fa222ec0f108b9559e20585e917ce559c1085571845e243c946556f8be6552aab6c519035a161aab5c72d0e521942ab4c59925013fb67f68610aacf52b4aaa9296a3370fe48cd843ea9b70b2c1878f7329b60bb2ab2c6010eba10a43a6556382821ea414347a583c21e9421e55619e323bbaaafc6050e915576301838908ba08b269ec4731a793d463d48f2b050e3d4439d555b811e0802aaccf191fe93f2e7e58ff48a5b17a48f542e98bc2054c29642e785ce0ba41f748758cbe1bc43df88750e49381e1b8836d1c0d555e699836f1a3953f603194fcaaab028401b845caaa708bcaa8c3e304254c1e1b290ef20bd48669839218a9b3019423d40478d5a1a443284021808e0084a6c554f89b241146a843d7a9660f5c7d7554d87f2383aaa5c5d90c211e76143879d24e9552621a8f5aa0b317fc82c55478bce1424316554583360694866554394f21cd2786c4b90e8a175222ec45d1e19524622e9490a8831174a20538588ba4e12991c45d26454d1622e9344967b117459e469f88ba1a7a4f3c45d13cd212e22e884aa2b311748ac532b88ba4caa86dc45d21b54b1e22e92c6a51b1174946516f88ba45ba3e0c45d0f8148d622e92349f7311747dc4fbb88ba3eea8d6c45d235946de22e91b685ef117417b458b88ba162a813c45d204d194622e8650803f117400f554182424dfaa4fd49f093e124c6c7553f8a823f72a9ec50f2383177c8e0553b87464f8aa9cd1410b0954de33186c09553501c55453d18d1a0abc9e855358062016c0f18092aa6704dc7ad83e304213bd627e8ef4aa630ec4a9145498a2216ac2a4552d8a0e3fc2a95c4291ec953d61f683e706bd0b8612282e0a19b117405e90cc90f71174062887a975726fc56883b115b127be4f78baaa9b7117433787c0a0bb002482e4baf88ba04444f34bab97562ebc2ca89f2a3630ebc220514387e646c27dac3a10881394e07c922e9293141c30a492b81f210c47da491f87e60ec421e46438862450a31dc3f919a9117e300874888bb24ac22e89491ca6190c31d86a129b6117a22ec45d0c16247c495845d0ebe53d2a89c42f0e9d5376305875ea8fb18148bc48c78ea60072230c55d1add11762308949118e3c2c22e48d588462352929c4251f1d444620491f29813032c176445d88ba1184a9648f18802379246ac3b92221117622e85ef24a5117647884611292117427985db0eaa235442a8f2b29ad21ce03b80548c9b21cc3268295181131ee8b594d6913f1a746ba452783ea07a42c4445d88c225246b8852708ba227a293c461129235c463d852688c311847f45389891a129c62250e1a8fa35427acc5df0a1e05348e04e31885a08b2326cdf7053238c22f8c40721c1135607c85f088c702ac0944461a9ba118463d894888c353744a48463113e53744a4846309e6149c22ec46108ba544a231d4dd1eb254ac729858f1292135448f861510aa3cac231464988364b6a26ac64908c211742f784dd09aa4e2406694cc88c7118c3264649aa56192431d86c09eb33d64a6e952c9eb310a42f78f590e8a3ea2a95cf0b2a5554be3af8db6aa5754aca96c8c7129154ae72994db1ae153762f394dcaa53106421f48d591aa184aa89c5ef2a25231e63d88c6923f1d6c48f552788360fdc21f552581f24312a91d4791e36491aa7dc5991ff5117ea7d845f08ba36446ce84871b5d54862ee83f7296d547e2ed83f9296d5266a4c93eaa9eb1174a7a8d9aaa3b12546234ccb81be332aa8dc759276d5466412860caa2f3fb421e55158bba218a46ac5f50bee2352a0bc82b0a353a2e2f58550988710bc304822d24f20e3c04d4935884249ea44fc93509fa227a41cc421282d14b69f588390a5930f661e8e8b18854fce19893f2aa27033426b4173819a05caa88c6b509b936666cc8ce0aa1f17bc0668214a1c30ee48705507880e541aa86c735240310d49144e878bde480261ecc3d092a1284743550b886a4bb23cbc3ff0f2e46eaa84c77f23751f563ea8206aa0f0c941dc8362aa0b0c941dc8423072953d622f8dab29ea121c6e4550390561852a80c5070c2553b642a8f2b237534b66968e4ea24f17fc2c24e53a9da24aa6f0c427224d32467298de105ba32428aec40922b9406e212901aa9db53b4a8184912a02190c31d845d0d423652a81c45d2a02117c6c75501a9da121424e845f29ea3682a7fc6030bd218aaa7ec30d020553e62189228a9e7172410854eda9da53d46dc54eda9e61174a7650af8d0242ba184c42f061153ce22f8d9ea9df047c17854ed890e364a09ac1350f9d3a8675084930952) (ReplayFast.packedGroup 6 0x4fa62ed916b23754f8e2c88ffaa78f103453c537d881609022b7c56f0ba922ce21988b2a6db177c99048f9881e23e29b0c5110b56161a99fc0eb131d4cce12992988cab0b0401982ba84ef195413b478f809e02743c74f0da9e608b2264c4c91e1947d619591f4a4db0c34936520d8c0a1444842920ca65308ac11485c92aa14ade2379229898612dc883c5310ba90d6e1ad9106a30f002400281bca2b3100c3ab944f0e79220620d875725b62204a4751138a3620acab44ae18bea17cc57050db87ee3fea82cc60520b1430e1fc933ca167201c21f50a1a50e461a836c6092a91419e1f99530a0a7124c82948df8932237a82cc1a920cd381e2f28e06a05716ac82c4fb78c0e55b27cbc409274d15262f285489eeb0fac86d4f5f8d7a444a776c75529ad0cee1fd833a8e730b7439c426d846a09b2704c90f26510e0621583809bef0f6c7cb4de3a1ce4562437c3fd10dd21261f988489bb717e49b64c0988064df249fc6091bb524e620f93c692631814ab5874c88bb41b422e90c4924f14542a543d9883216f42df84ef0fce20bc1ec92b69223545c3084907aab2214a120c23f048210a41f749038a1216c482448f987924fa2472c4111811238e3ab891a919b191431e823d0476023c45f48c99c120a6473c48c38c8a18f4350933283cb0fdc99f401783ca005a459c6010e9d229e28395209143177477b46a389f65482319c70d0e1218ca21ec4050eb20ea421e42f58b2e4a02105c6a305ea230c464820b11421d5c11e82411166552c453823b119a228c47148cd87ee105c9f19557218522ce46688b307562442466c23d0482552c453c3e30e620e5a450c8c90d460bd446184370c7a002c00d864f0e2e05dc45088cc84171a8c17a88c3086e18f4005801b0c9e082c472871702ee2286453876d27ee22849b088ef8ea63fe2472c8c911861d5c472420b91921a8c17a88c30eae082c466c63d0016006c327871702ee1db49fb959c91931a8c17a88c30c7a002c00d864f0eae233446182f50d461d5c477841511923dd2477c3a107ee090411d843d2186202438287a9050e05043b6959f11920d9a46dc7051bed233638b81770eda567a464c3a1081a23bc451d44f1e991a8e17a88c30d460e8445183bd11922334ac687050eae23461fb90c2919b24e431e864f0e2a230c17a86a311460fdc2f083a10eae0ef4464843d10121ea41038141214251fc2d7823b218653142928de311dd232620a92291199228e31e864f0e2e23249fb88a30ea624e44838fb71ff22442464c5af0bfe1db40f2902b22f11a8e322863d047a08eca1286a329ed228e49c9407120d16a62f183f7087e555c99042f58b52230c3ab88a305ea234420d84171192513c92e48c98d76457c8b488c891a3178ca4788ee85eb228c3ab82f50836105c46d916912210bd649f85e307ee191411f80110476430ca3f94c5087a02ac35a880905ea1ea42068287120e3ec44988345124e11cc6a748a38eae0e8449f88a311de2394483834307461ed4488916911a2236c0c18eec9147178ca4792a30836106444d88a311b52396206954a8b5316a445947e1858e1b243f08f4c8b53230c2d488f91172178c3ab88e511de1034391890691cb178c90c88e491f322e42f183b1120e1034477875725462396a47889b0832228e8a788f88b531d5c00d8011037210dc2d488a30742234445348a38bc60fdc46d88b30836548ca0289028b531d5c11f823b0b520a1c93a8141015656ac3828f39112220444518f5f2b51228e00d80110372178c11e83a121665654466840d11463bac48845a98eae006c00881b9086e08f43d8889124ba16a41d090b32b2a103447245a98f62224492e86b5047e08ec2d495a8ab5708ec1b290a1074256a6ad4841b11b556a62f183f7114624fca91948f1191567e9fb88a126c156764508d02a143090411d90a09147228ca47c757291d56563ab954aa94b192c32294a525990ba628782e8aac70eecaca55578e0a2024ab18364aa97090411d836186c253841af420b8bc60fdc11f8241047610341b0835f0e0a050439d888f1dfe082c17655378c0608b29f4c24104760d7c0b693e8a2bf1aec47148e58d762392643d59f190e3206ace8c8091fb23f41ed915eaa3717dc7fb531f8bb6546a861d31f087938de1fb90c32205233620d84171199381e2ff85ab0c4d37de0a0876c921708f411f84312a6d24062cf954a91f7191431e823d0016004411d8093117f1a8415e48b9886a3dd2457c7591289228645c88a1115d22e645c88bf120122a62bb85b8914f22a445348e591ca228c1d588e2914f23ec48583b1114d34ce6998df72aae34926fbc3751c0e37da699ce371c0e34caad3c2451bd134b62148d2ca6cb17dc9b25013858e404a812c531210934b647786bb2049346668c8d2cab4b0a4c322863d0d4532266458bd7052e3222ad1cd7f0e6e35ea9fbd3f7120d54de07c830ea04b3dd48128645052618f411d823d0d4640329fbc70f12714096470840b27ee409446153f78c964ccca9b8d76a04b102c203800b00360f2c812890727ee22caa7bc64d11c122962cf94f6914322940a988a0a93f133417648bf829222fa45ed49f1179005e3018011002e3d3c1168431020556863d48f2b068621bc6a5502b8c8a00447e74ca38866328a47ed1bb0efe247a45cc14b029a))))) (q (q (q (ReplayFast.packedGroup 6 0x20f42fd84eb0bc2248c7ed483d89d6164c494452b925213ac9468fdb0b26234c7ed929701b613ac22b928d08b252b40c1922b0bc2115422d95650e3e159441e86570a56052c0a988ad23fa23fa469cfe92aca1b0c38f8f4b11a54a36279932b1fb5248eab2871f124513ae275891d12761d742f286010c5a18ac2c78801128213cc890d5650e3e3fa436189331e97116c22b84590bf213a4420855e9247116c22b912091d318642f4906317d6233e25d853c91971424816483789e618b2400c8010bfe551c41ac75d1fb5200644e928d0b5624ec94685af0b1e4d144628fdb0bce418c0a08f0b11964a342d7858f08aa116c2ef852b106e20d4410888b11d22004a3688b49003177c4678801124523a62ef85ff09e618b43a988e908063d2a474c50511d1200622d845708b2037c2fe8800a51b4a347ed53618dba368a946c5ff251a1d4ca5041c986ea0722946c75d0bfe11546cd862b098618ba7edc4eb12393f368c686a0927f4314896893e9e6b48349094ddb81e208f474349138bce531c31448db9e561ea414388db1e7120be2ff93608ffb08fc00b846d0a9513ae27585e70a121804314860109d614242f389290c5a1d4c1fc8913118a178c41785b10b5e24ec4a08ddb11ba1ff44994ddb8b1e115c22c90c520de036c499818309ee48aa417c9130b1e13ac284892908ae4f742d5882f11ba41bc499895109ee3672489c60109d614242f3862d0ea6163c494845b1d0e51240a083e3081e24248e0893b250a16ac0b8882f08ba2372417c941116a539494644538bf6065495784530ac113ae275889c905344b42c444eba6e613ac7e688dc89d74dcc414882f122610d43019233125224cc45a89410bf213aa417c7571052376c40683f9105d376e86280db26e61e54494930d116920be20b882908760eac45a482988b6115c22c94f70c063cd444e8929122624cc20b90c520de480406d8183128217e46ed8829105e1ddc40885690e3e49e43a98fdaa9ef24a446e889d0a0a3f367e68932a6e7141427f892289d7116c22b84590b3651b440f8fa5107613ac9b985609f9b106c7e654e59282166c45a54a58b0a1a541b4452988aa116c8dd870f0a5152462c989409f9b037c7e65121a1b24482a36c45508ae01e4255542b806a509602f8092a51b17ec946845328f13eae1fb83b11f56458a859c3f721651ff620d845b08b217f43fe880f087d38de1d58e36a7bb4f744624f098bd2104478493f7923608429eec93b116a115422d85e102965394881464f8c9e24229a2d34511694df619283bd23d94d162f1845508b6052ca72928aa657179c85252e78cae14aa963c6030bd218b27e6c45708b217f47e682208f7b204432445c788b611642e387bd043d348639885889003348440052c58eba18aa946c45b08ae062c2b052358c0e45e20f0c07707660782910c70529092eae3228230839f073c5d551c38eb654828d6c7571fe5457e25b90431fb91ebe8b193dd0f5d436622c845b0fd13ebe2028faea19b0fe496293b6a197432c1d383ab16d1432e4f183a313e941de5df859d179d416e43d90cb01513eee0ab887a9f732e0c3878bd09d070a548114e7d8c06212c1164de387ea10ea69dc42b077e416a69ac75929ed34c6a9985d49a5b4a2c2cf95029947156c2ab8d34817f005c0bb817d017e50aa5d7c31d23852cf62198f8e93cf141c91049459a6a34ec2ab8d3892631bc486c400b801624c222ec00b08b9246e00595549217002cabc48fb80165512023c00b008d23e6005956a91cb002cabe48e380165572470c00b2b2d233600595709197002cab3487b801621ea461c00b219922fe0058bae9173002ca48489b80164b9a427c00b2689212e0058b3c8d3f002c34f46518016279a327c00b1095192e0058de28c8b002c995463d80164b1a2c5c00b25190bde0059234847f002c7dc423d80163eea11dc00b2359082e00582f681ff002c2c5401f8016213a00dc00b0ca1005e005801e8023014c83b400b8022002c11d823d20190046ad2800b8416002c9be860b0c9d002e4a288e10416002c30185e90c8a18f411e823b00222334a12801704220f8ca1388be80232384105800b26fa22e4837840f0022230ca52838f1215004647d88e0801703fc44d8509041603fc066820b002203fc44d85e90c0218a431e864b047e08ec47286c10016006c43c8f410a82136244dc20b26fa193e471932481ff328c07f864e8023238410580111235193e65288cb113500469be86450c7a08f4327823b1e1650943af88f9078617a438b8d2d27ee18f432586c10c8a002c0088e7d22be34c48ff80810d4211bc7e78e771c8e121c72b4d31847a381432280110036193c0e087351a620dd4741491ba6fa246a696c5e90b62484c0b3854d8a9a153c2e784c70c51246e4718d7e848317a48ff420b841634b42048240854f51b415383649217182421a890b0c96191432788c30d9e0f44a868750915f17942db420b9236082c457820b1c4f10dc9924ddd9ff20f5214ccddd0532389c14b8c6e85330a9414c8c22aaa3103ca24554baaf63fcaa58c6bb2a91511e27d94b087b313ec36480eb07b2511aaa4c4fb0bb63cba6abc6c90ee923264648d56aa630fe43ac85db0a0e547e35d8f2eaa2f1d64a8f54f78bee4e52a79c5db1de9535e2fe944f81be4dd2a02c5072969) (ReplayFast.packedGroup 6 0x2c64c98507139a264c1c087590bb6523c22c95311dda1aec1ee83b50762223444787dd10e220b447a89ff0dda25240588659049a19e42d1886887030e047858b2a93af17d45e449cd960e2ec24d1c64527390e06583838113261d5451f89f113464a8c4e68609086a41bc4878a5313ae29244fe89df29e6215442f834325f9294e2ed83f90a0e42b449d4a3f960e1d542ed89930702182421a906f218a243c06d91210a0e28fc5298b6514921c8c5888b7496cb141c86c8b11a9e6215442c885f0f521e54408811b088207447784a538eaa2e8c95194f3162221543d4851b16ca29269b18f49037928fe3aa85db14a6298c1fc85f529e65014a96885f145a105c4088a4908823d241d88a3ea44f18f4966520d8bea298a8accb4f16ea10644794b0797a60e048ac8b07141142b62fa89fc960f2c1c696c40b218a41bc7ce85ef27ed2c1e4c98755160e10248568a6e960f1d544c98507241217d4a79940510aa28b4a4387a91f5e34b4a4a82870d6a2c9c3828141221a2c1a904d0d914c5479e20194b0a15b3e1c42a90aca2b30e048ac8a08a3c712bc05591c4a2b3182421391210a5641349765121a24229ba8a9d2a3165544863aa8993179253cc42a87a91e5649d494582871e72497405581410e0a1ad48a9912116a9454e3aa899329e62154795925d0d6a1ea493a80ab25161b244c980e10eaa53cc4298fa509fa17d427784af238a2f3a890d1c5221b16e4a3850d9a5462c826f1d2ff2a852c1e4c98b2129e621543d49275251602ac8e28b2687032f4c4c98ab9160e0e0269ac3ab25e52c1e2ed8759295e2f221c0c381176122ee2fa8aae889f0fe469a438197a6264c45d8ab9221a3c2c2fb89931bc6264c2ed910d081617dc212912b089e1d4c86c940507022c1a886c5f7221a10248bd87530bb6141c30988551f0e29ba886c5f71bc6176c2fb8755280a28b4283861310a6215478c87a91fee458c583878515f92cc6a2c85b51ae522ee4c98ab911763c2c89048bba21a17dc2ed94b91466141c3aa84050c26214c42a8f190f523cac7fb820722c63ce459d814111762cc21ebc32522ed0e062fb8507280a102c59582cb0702036c1eb86b5257544862fb94b9280a2bc2886d4b913ad437ea5c8b5aa1b3062428388b69c2309ac70850d597321fcc5c050ada9e62f226f1d405139929fea028a7e97d705041a648e9a2a62fac2f486012aca1d74852852d097623a48f185d48eff3d343bf8de2a12f17a45f38211006e416e2168e7d01420e227d8c423077e44aa3f9c7f31fed3dde004851c86c31034127832506c1251e2048a79077218f412d932c928320248d6493b88323fc2499c4fb296924a6072891710a9249602780e3122f1ea448b491d884213ec07594b2922f0cb420285e3050e08240988025221924265458d4891af17ac461846d1eed231634a88c488af23e444e432d91ae0cb422b85dd126617d486c94c891cf1cc446a48dd8ea6113a46bc75508ad23167d88481116b019425e489987ee06542fd925a906310bc39587508c9f4b3428886090c9e12f2226c75723350c16364842106090cb6226832d128d183e21386070c1e37822e3c08d246e021c00b432d865a2312297c8f90016557c219926a8a530304069801688bb12f491a8065014e1914081432d8a520cb445a85a31251116e1d1879688b31aec8ac4455886a1172196c529065a24ec19684550eb2176c22d8459124a480487388dd121217dc9044455924a480422a85f711b9115648e893b0bb6115422d84590bde439c3ff9063121220c4297432d9f7e4a4c909832d11ce48349428917113217cca02432d9de60fc40b385db0b1e116c22c875911ae17dc20d85c70ffe060c403832d03f5235e79a8ef307c6484ca0480c11282235c304869f045925062cb8928924b25042c8893a90033a1c06685ef100114be0a0870f0a5d2006a048157100123360b28e2323ce21ec0d3808303f1230630385110bda08acaa990ad05ed22ee382950691630cfc6c34529924a14a4462489d8c0a144421a82f7259a08c4327d12d0b19183e48d822c8a53250422b85291182183c44e91c71239183e2fb85db21b22154283860e8a5322ec302891d11ba102c21488cd121e24ec32788b10a5122ee45d84569fb710d4398931a91771d6445d85f51265377e28c81ad02ba377a460c5f711813d2e27d860c92931d6c4a44ddb925e4ca2400c21307c624bc1149553033e200434f492f81ea03c400b492588ae17cc22c845b0bb61d5486f49238862191411445298bbe14a2482c69f20dd23fe469842d0bda08a411781ab0ba221ec82d883491a703d491348bb8bb622ea460c45b08b2176c3ac90de9177116c22c90de91631d4c86a48ad8bb6184241ec5e1218920d611e90969003174482d45e181ea376a295c40b084e2332275c0352341115e226894686fb09ac1be444d9fb613ac28f880108ae1784460844d0a5517862f0928d22423f6a226c44d0b6d178622b883509d6163c29585930a5a22ea295c457106a200429688c088af13ac400852b124a5244295883d09d6178422a845b25ce115a41ecfdb09d620040a58153116247f44824457907a14ac4008fdb1fd21b0c9468827125e115c22c84ed0bfa036c86288d6907b14ac4008fdb1fd21b0c94684eb08b6115c22c958b104e13a4497452b8a56)) (q (ReplayFast.packedGroup 6 0x3d0e3038431045e08b40d686449e2f53b43094f0da32247eca954f03a31a433a780cab50e1e2a5277dc19d002d362e81383ee99671c3c5024bcd874a26fa5d1d1410b0d2e668a090648efb17dc3be936496cb02cc9d24b5997462822578c0df183d29b627e8614945b1b2482348e98dfa04ec28e438187f20d0c92341d98332055c7864119a71e499a058c1d90702109447481190162264c2f38a2d1ef62bc453685b123d52bc63a99152958318e485f4aaf8bce18742ea4a898c4a136253fc035040128b60ec915b0231217635a93868703076408c83810162179c4c986010eba47f4315810510ba16c4529871919650e0608c81d9070202c2474ca6f0232076405892032526294c5164381884e180c7f492772ac9076608c80b1070207622d4c46d0a9d0e064c9838117622f24a6b8ab8870345a45d88381082e2e621c0c8b911d21d5c6bf85e307f2431406d84330c023c0421f880d0f2a2f241c0891314fe4efa1c0c3f9087e20243d492750156178c8cd86b522d216c4312938b0702136402085a894ff01bc8cd86b526421c148b48601122601ec49f88bd08da0e04a2d91bf158123a645c940914dd116e2d894d087032e045e7845b173107665448a7f023202c45d8899307f20e0447481d88703264c3008a6f0bc6179c1fc9169086a43141c080db087e466c990880d0d6a1e54438935125da029c05284db09e6046c49f8b5b132629bc5578f4322a52abe5298bc90b62185c48984950952367a544c757176129fe05881190c02480c4c98a6d1de6484c1f19351020a21746524a6d8e32294c6bd411994da10dc08c4a5394a62e02536cbd317621d6499241d983b210fa1c0c4190701034620880d0840b3d34825885a8233081408c8bb094a71c3c5e7411982322f4a516d2931015046653681190eaa264c9049153145904664c9850714da294c4c98f9d0156046445dc5f7117504663aa85db14fe184c42c87951792037c08c4a5394a602c2536c755132610247858a6d0a0e176c5378f8710aa53cc30985f7155d29b61658409084a02c44c991f321c645ec7bd850707de35c445c939900120354989833110861c0426448238ede208a516c5f5126628b2529c5ef1f3a502483180c102ae1a7c4914a339dea3ef454d464b8f523c5a102cbb1040a192c5e949f18f663fd2325c64b132521764f88a8901c22aba102c993084e08140098b5900322dfc3a983ff0c1243145e392ed26a213fc36480a71f3a29b42f194071e5e2f3435a91c4840b109c0588609218a4bb49a88007014a3e7442e840905da08141798f7b230121763aa89932412454c77d8a3290273ee4405c7191af5192e86f8ab8870b190432386cf259902c650483850eae0e144c980b107f22bc40ecc8071e322ae420d8ab925ae2f22058c0b116ca21740ec838483bb177ca0141d9932607648a98a6e83b3264c59586030bce192c409906f0306294c0d5852910f205045d1844110161e8c0ee81d90b1e01e44894a53a0de204c3258431086e38240de8a5307a204cc7e384c11b152bc6578843e97470ec45c04b6590ba0e143ab8b65082e2e6416593c71e1629bc2f1872317012d9678582cb16ca294c1fc843f10123c2c21b8a6f1f0e10347b14b65a78e2d9453788f317012d962f18a6e967704fc00b4af188362ae242ec85d070a264c5b288e916762bc454487570c92523c40385bd1e3227c41104b3b93261d5c59d4b6590ba0e144c980b116ca2bc43ab92a3174628ca5b2c85d070a02c43ab89931fe620343ca8ba3241203845b28efb0bc63c0c58d4efb90d228b25d1c4350c06431483792ed26a2029c82692391f8e14f429c9535127e22f44894b6580f24efa42ec38507f202c44c9885d16ca2d3c5448757257d2d963ab885d16ca2f2259dcff3101a1e5459d8b65aa962ae259dcbb7155e2cec03c93c290bb21745ad4b3b8a0a13fc5db485d9e1629bc3ab8ff310121ea42f18eb1015610648cd86b5086a180c2f38b3b10ba136a59dc9931e1629bc3ab8ff310121ea42f18eb1015620343ca841923361ad42798b3b081a0bcc166950a967710647d5915916de0384986478f9eee11ba196c32d0f1d18ce19686328f3b0cb43ce4b07865a530a3b8c32d0ee109b6196826c8ed30cb43b44003865a000a3b0c32d0ec1208e196882290c30cb4430476f865a1dba3b2c32d0ec9294e1d58b9891d3106c20c8a88870b28244748bb1016229bc5298b070eba3fa4ab286cd0e3e10944c985e317922ae42fe80df09fe218c59584091f2e0b2c6f1838521a92c1e21285e70c064a5ca5680fd160e18b431585b71fd25594366809b071e3f8c0de8e09298204ec25b8550960f1d4ca568951252e03f42128993160e2c448a94b0793262efc8c380930c06179c03c850517f618945834b11884a1024165908721752c1e8c38e09012612dc45e4a538162294c4c98ab9179213fc4f88b5b17922efc21085fd00f20152529c5e70c06109c94b94ad26a24bb405392e90eba18ac2db85e71fd2559439785d50a7a14cc83d853120bd28fe20f8189029641e24ffcefb24e923a605888e9176127c606e80df169d277e3318fcc939b366c4a4c6251b2523d6207909690d31b2407088868cf3178c8b140b181622f4a19dcf2b0676403a21cc3f9083210e440486bb058e0cec94a40b1816228221c0c4171675) (ReplayFast.packedGroup 6 0x11cc69445ed8c0e17b27a8c4051ea153861d489e8a7ef093c7b093f729c253d2ae4c10129515706ae08478ab8f103c94d815d10f6084aae2c63d0ea122661d18898ab8735cc6ba849d1ad951467e7836928a15706a6c95bcab7f335c2918d72988b31247508c44ab7b1a447e28312ab771d5c4fa479d82621e72abad48f13a1251e208907e85ab251c16a54418bb6500a113c32504b6103411348ff91fe1e9a7a3c2d1002d23fe41d8f548b17378c1f68f46818b234c47f80f10b1620d411e83e5018a21ec425918ea7b317ccaba420b8822032c105538f881a4ad29a4c609086a4d228d5c3b921b9251e3588946841741bc862918704160832524d2e914924bb28acd2791fbf04647fe4fd19fa24b324a3d38f2599089e79587a9044d096e127840d256a0b3421783252702096c12c863d10964b348ac84bc91ab10bc206832507de0b349c083b927b2251ca2088d500ce3f7a80fc2d1203d213e06583bb049e3d84a7a82cd109e021414091aaab730fb41f38362ab6f440c4b44285850a494a579c0f915e655faac0c4212b0156d640392daab67176ca4755b18a22539a69ac41b1a6956be7958eecab5b091416f55ab8eb627d2a35d46b1ded3ca61fb8f28ab530eac4c24f2990be105c1d58f28ab4b24cc559558dab1a19429d3c3c5274d568606f8ba6a03f10ac80f559f81e603dc00b559d8c164c92acbc02f012d565653d8245150556460c4841f2ab9563611d866ea3cf1b248f35327883a09ac993558b8b3a4fa2abec3ad06f91ae635c826caaf727442cf8b28aaf32aac2d189b8aadf16ec6b9530b8e2605d4985554d8d3a2d2aa98c5a31775514ea9889daa14f514c85389f8a9770eaca5d550d800a54328f3c75523cd1dfe3ab877e9133107c44c48a38eae228a47ec3b111f92c1e3ab954c80a7014c583498b8a0e262a807c575201d0d2e1fe834a86ab10341aa4bcd874e2f3273ec5912add24ce2fa8932839f10dc0e7429d885a39f213bc29d04ed3d662ca8f58946b1d5451a513b859644eaab1c42b2ac555c685d82cb084a1024980556d880a568292dc41b24b52c1e3418b06830310140c052958eae4a5221ec41708791fde15187f6aad70a8c89a55678832106c54649118bba0fdc488555d829241e2aacc30109c60bfaaabc4fb149d555642f88112359540e2fa8ab28c97103467b95030c9555162fa85f71541540e12783d4a65310343254ddf8742192a6edc41925b523062bb84bc8177031c05d93288bdb0bdc11645cd80620492117c3f5202105be2f6860711820314aa940b98c0e377c0b780c5017224bc17b822a82df181c6ef816f1bb60bdc497822e82df103c0b7820c845f08bc1f585cd2aa54ed630293b50e62540a327c1b50e62193a325cf2b0c95550e8bf896ca67f1a2c2c1517fa67e25f2880c91d131d362e06d81832201192e8bf864a8dff1bfc6c55487a90e182c4c5850b1ae14cde99b86cea3f310248fc553b898e19daa99c0dd01be2d4aa98c5a3169554be9e38b5301be2a32a8ec42900154cde1679336862f499c18b540b87960b02061c2cb25f20b2c7c5827d0ca2502c061458d8c0a1d042c6550d801209441475503861a0e6a53bc0e114ed53de11f82009a4306a4690523d8cc648f22e4c5cb0b921612939d07b24e553b630293b4a9cb109c948923307a61122a68d3872939532628894c72986024aa63c0350062152a939d2730d9d530e02d805f22f152e616094b1a31a48aa8facfc522820e6a0d7c1af23e948ae160922b0571529616082b9293319a48025487a90e182c2855491898e0bc2a43c5071ae151b688a8582a3070b2c204918310852f7e3d9925c837f06fc5ef8bf503aa2ff2a2dc5c90ba213726c2d12d2b210a6e6c28bfb05363582a22d3870b054fde127932d1ec14f7606e80e1136519be179866f05d94f3e7f090bea78f038406e8ab2a78717742ce9498a39f473c9e7434b863a05241a552bfa57e37225d5c60703462eaa480c90110564a2a483c9071ded4ab62e592ac92cf259c93c53bf91f2557a7afc7411ebd412e389904aa6e714442c1806920c94d968a09240a68b09ac6ff532985ee41ba98dc68b0b114c3620b8419167d3d7e7af88f8a5fb3e7c77b52f389fa2de2973c8550f524fac55a528d8a224a3295ec3f3257929462ee85d914a14afe2438daaa577161c2c181a721694a362d690c524ef068c30394a520a948ae33486a0a01f15cc915497f8c16142ca9749678aee41ba1c0c85510be20441c0495b806a00fc0fc40c3a01e030c00b494b9296259c4ad814912fd49ce16782f2a0ff0b2c83f502785e60bc401e9026a3d71d7c8f5526b88220842923c5f7288948ae966912d097947ee6308c650da2318a8f5cff923f6432e8f590cb17114826933874ea3d7432c8f551fb9ff20f446c651eb93d20ec45b1519187562e4a8acc86b21a9454e5b4870f17590a3e1988641051d44162e59104a24326048dd8990a1bf26443878980a1b31acc00d435587da0d5286ac325073d42fe35f86bd0035403e807801689af135c93984da9d5309641b34e9f9d52237ca8e8e9e975710c45d547998c2a1e6408e50878d5e3d7a825c46b2939403e8138efc8b9b17340544f8f9f8a44b47c74fe386560e527dec3f32a753bee0d38efa9f2f069c2c2805f03f13dde5e2859f14013d8e1f5890f204d))) (q (q (ReplayFast.packedGroup 6 0x4c3a46ec1830c161c541b38141110600c485385bb189230445588a1c8233046450082ffa3ce274208cc43502320bfc2038f1105ab1e1486280f1086a1824487906f230e0b5422a9385193d0bfe08c860b146a182c3af8dc08233431407884350c1217b408c840705fe17ac1b9851102ea11b4661855106a70d4c22442ff886a3c4420381b50172431406d88dd0fca0bfc2fa91e712022ca217fcb25058e10047a68885111e1f7c77f8de515be2e3c135841d05fd1f9653391e7145d04660da80b90c161f943af81188fcb182c51a90c501b650fc52887e51c6e2e9a3f2ca4f144e291436484fb0bea107451688050fc91bae305875f0d710c5e34e86ea8233182421a8ffd24f20c5c08c4e37962a17d430888550f5223c45d644db8bd61ea4795828724ea3ce492e814101561c1435a910d09b50bde17b84bd1e3a24ba6f7c2571bdd217693a925d01562172708d1e309dd378e8c6909496431404a5a4af38c16573255bc4351ffa49e4933868f059e378a532cbb10b2e2e82402c82d100a3c4c306460f8bde418c30782128b473cac3d4840524ea0a1c39e80ab02821ad498342319392168c58b41438462050c59a445788da11ac22b4231846210dc4ebc60b2b9d1bce2098ab68b0717741fb923484631d640a1858313c610642ed83f9046253ec5c04583828610dc30591ea851b1b3c3488582844f275c5a641438286521caa88227146e480414685dd167e2d4c11884170eb613eca324227a90e55440a18a3702861bcc3ad89db16b655a442a885f10222d4c499822715e9270649989c093af24cc57748d78bba184494085f5169d1bce0a1875b036a17744ed8b53167e3ca477b46b9819e103493c8ffd0b171a3c939428d885a0c9491783bd03420a344698af28287050ca4343a989e604b20a1c4370c16573c0a1840d086a10dc305875f146a3ff493c868f0b1649e438f8ffd0d1e033c785840d0c1210d421b81b50e520c5c99a90bf275a0f541d486b9149a28841d58e10875310dc1ea89e9137e0ea470846b9883246b40f288071012052c3f79177172a2b9c18d83ab22e9050e20c95510bb6050ca478a2e828710dc305875f146a10642ed95750d720fe40a186f309e624ea35cc5db1ffa182421a8419062e1ae4a478b28862f0dcc2598316913b26648f389a08de717cc2fa948f16411ae620c814b03c9196e461812c8b3f17cc85641438286167c118955108320fe44d38a6f0bb653ea2cfc143083202e41fc89a714ce176c2fa8ffb0b1e167c44e8a6a8287050c118853b11ad08c62f989d68287106411881b5028617d45008bc51c6e2e4a0a1c1432bd906d621a8a6529da3f6c39881b521aa0eec435414387ee177420c88d72af60b1c6ed81e51fe2201c3ef95590302376c40487a91d6202bc05a8807058e0fdc20c8a05172a4c848cd81430ff6196c37986b884630fdc2ee8609086a10642f583730a2212d444e858f11ae17d459282c72b6a4c840f287fb0e0a050418d855108da0bdc11848d78832436a44ec60906e612d42598511209623e444e93731f6e05d446b55ed88323ddc86d53658b2e267a21ec14101564a7a113cf2b263e1c14a2086b50f52176c1138ef11d622cfc0a080ab087a4a7c56552358bea13ec49d50558a2216b40d1923526ca4152af5c5f307f252347fd8597131954b62ed83f92a5957a677a8a669b83182c29d85b91b81579e1fc85db1ff553de7f0851ca1b7177486d45cda09e00dc2e642d5a1920b541f75185884e0e0c1c7844707de1ac496643fb87f6108439c4ab7886a3ff493c90c5156e41ba7d5c5ad29ed1fae2f18faa869310848c242db863a0fec40482db0fd60d229aacf7506211ff62f587fc85b7201c40487fb1e560b6a59dc08903de2cea7c9d35505bd0d3e8dd870f02a60d3a1edd07b0c6a3e4a177c3db05dd57963ee888d1e9950060cd9400924b106c7f9880710123c641108925043d44a620d8fd58bc6523a6c4c6df1b111ce616386bb1faa0cd439c9128a3b70394027891682df17840b74fd5a3b60ce47ea82dea13b0f9484e526f87ca04fa7ecc009000a070255bc6b1156d31860308fd924dd314e6308c5f0922314aaf1cc6b1dca0a7c712525f800e497aaead5d517a5220e0998882a5a70ac49378124846304fc4978230818f031c96955e1a30e413aaefc00502ed57762d981fa9fa31b3c7e855dba67a3fd28c7c1f7011e2c220adc32b02b6463a411c0e701c6208aaecd35b1185574646195d0abaf34348758124abab166c5e0558389ee560aae9d11d1061574626c84db08da51d625a8016a83750cc2668238a1431a9c6c44bc78bf617f45e3508fa8362e0a1cfd08f073d1f061f683290f812bce078808f02b207da065c2cb01964282106c3f907460ceca3a41d7877a075a068c2cb15e5032e20880d10196083411c81572b3d4f761658f7305da0c1c0924af3aafe394c21880f90332067c579823b047145b613d923722760f0c9ee437da2da0df2ae7c75f2781573651a93249d0b3ee474255998106005aa0dd41b15d14f0630484352781075e93e83251e8a0594207934703ad4f7607b80f32b32005a11cc08f024905660ac8169002d08de11b82390ff526ae9ee89d301be26aa4cec3ff080a2672ae5c58f0c51483e2fc920e8d5f1d3c3a6911d0d1e499c39a856d0d5d34a60dd8d1c8c0f) (ReplayFast.packedGroup 6 0x10641fc843f101e20b473e88090f52176ca4794f10bc22662455c5f3138a2c844f546158c1628d42ed95810c291df645595ab0efa10842f98555118e1c0495895b31395231e30589c5296a141c2ed8eed12aa223c0b9882d13de1842455c77d0c1628d442ec5db2b011df63be89b113521064ad9477d8eaa176c30ad3d910aa217c79588111fe63bb453e42318f42011c57982310c2a41844638ab90bb6241ca43810b0efa14ec49688d68efb1df45314615808e1e841188ab90c2a2caa3bed1c7016118569888bc8851b04ac0948083118508c6579906115e618543be87a10eaa471c08586050462217407588ab0b1e0a347bb48ab8bb61084172818311ce23aca4b89a11156235a475c90d11ae291a42ec5db0c0a1084925858f10ba0a3628885eb210e0a3242ec4210bb6492c4838f76851b1444302904b11f20a34a9542318842217428885eb149e29b40758a2911d608c446b4a6d8bb617dc110924b0f6a163c7a88a2e949f17dc52780eb14da54c459089f694db176c513c5f7144d293e21085f7044256bc3da485d884217dc2ed885d2af6492c30880eb10aa28a44e4947b163d21762ed85f710ba03ac7bb8a278c222406ad7885490bb108492593111eed1df63d087550bb61df4880461595e6418430a47598112566230acaf3008e521c4dc87552b4a1d642ed84290c0a240428885eb2af2217430a88550f523cac7a8828724ea3ce492e814101561c1435a8fa708d611b45418aab275a4adc9f28da91b5d24063aa8759156a3c144804759a38e286a1a9c933136506063ac83f70bee10646ed95b51012060478c87a906a63bba415c4050bee492c17286111056178250ec2c723a1285e0b685ad2755270e21085f72bcd24562ed84210bee492c30882e501d6215452789150f5210142f049bb825a04a402c80969223203c416896d14da2aca478c5dd0bb2285a46ec9971e9a26a246bc5dd084217dc172924b0c22013c07188551e563d3448b48c5901e20b4452cef71565217627d8ab290af13ec550477d8a0e1df23f3c98b1ccd039607289168f4302ec59a479d8b2216745a44191883e17dc2ed861105ca492c42a81910f52245c04e92748e030fe42ed859119a91a261fb863b88363fba0a1c5db1dda14048b540bb8286418405d43538bc2088205dc0bb0bb6050c0e18047151a17dc1a988f7168a106c1fc948f21862bd47778221250e28dc31d86890bc21ea435cc809160d1a262ce8b4a8c77103420d85f70bb618444888ddf10a91786027879d040d0d4e5468b4512fa141ca8b42f782b2080216ac6a71ae9050e0a18b34844f3bdc54241438eaa011c0a189db28a6521c8e38a370bba2a342fb8407292e184459f94e910a9077e2ed863a8287567405dc75b1689011e0a180bb008e2cd46108b44808f02ec0a19487166a2d142138f11080e55448378183044e011c3c2844906b64cd41d089db0eaa178451b88d710ae1e8c0ef806f28d22b2a113c9db15ea1a24aa88a37080217742138f11080e23c4103822702820b542f590c501e21824203842706e60bdc661846d06a63e9a344c7b111223bb22f0c59916b506d651b923115e902ee0da906f0c1210d44879201041602ec0a18b690bc2102422481ed16f22e045b88597278917865bc91e7160106d605d89e301761a24a4390c501b641bc8e386090bc24ffc3a982511486177407886b9109606d42f5846d16f23bdc3808855095e1ea4795885d0ba91ae605d8689290e41bc8e385e104a2290c30595e1118a16d44528b7c84a3102486280f10c1210d491985ed29ca4cd47be808b04a21afc7e682bc8bc31a24a4391c7218a03c406d906f0176182c35c87a10bc21f9c2f588c51096032423687550bba23742fa84fb0e023ebc257951091bb2be45ba8eed1f3e4f62462c5eb20de182421a95e11c12057c2598fd1110719049ed47e78bc2182c0bd85b5114a2bec8f38b728f4302eca4386890c12431406d87550f4117862f089dc8f43471c35c85dd0dd60dcc2578b790e0317d436484fb1dee209427746eb8c16429cab745e1a3ce270a0afc609086a17ac8868e08824f03142f0815f04524f5c093427184e20c0a35cc6b914490cc638083308d73479c51e46898176050c5b4459f8582195488543678c9a43ac6ad40bb886a02ec7bd89d68417231486392cc82772c545d38a5717120b1c20086c9083a1f5a08cd0c50c1210d496c86b108864b3205dc609086a050ca4390c520de243c0788119081a011c05d8f110f0a112499a918721924c8c9c082c50276082c2cf90c501b6182421a8a0113d21b2427d841d0fce12bc2f58e088417182ca2c85b504150d6e30484350d12378c966420b93d24d144df413ba0de10d4304890f037a04ec7eb83a1230e082c99a93ff0ea6060c30580cf036a17ac2ea910d1fa20d6c8c6949b06fe12e47bc812d0b1e01bc51385dd201a077c57087a310ae18420dac60b166102ee08c8047081a182c3af8ab6808f103486280f120de182421a80b9036a1ae405d86eb0bda4cd478882590892031c17683a10d7e0fb47af93e5259a447402387a106ce0dcc25c8a01143a26fa1b3c60b0e2a0d9c4418031214e16ec6248c1113751e8606386bf008e096420682ed07da1d4c0c188dd06e605d423684b92122010c2c7806f144e077c67b87a0944f299c5108a1d89f6)) (q (ReplayFast.packedGroup 6 0x5a45414693a3ca02f20efc16903bd19ae089826f82d202f40efd1e5154d056679c94851419044e08990e70179044e13780bd02b2163c08981df083619ac91f816d0a22166404a86051f2d19aeaf580b083bf077c089c3f90226106c453843f100e3c645408a668227056421b8169017a176c335843702262442335c58f017a517c0b6894d14362a0c1d092e50c2b1c1499d415987f20564a468cd503bf05a44b6415983be10dc0b48159016202f43358113a6fa044a0acc5f303be10dc13781690bb6184442a885f1e56204422083a10226510498f86b50e0a141c05e8325050601bc3cc958f0156036c30a815906ca00cc8778017270e5202137c0bd21ce09ba185cb0314662c32137c69304de02f418583bd078e0e842ed89290bb617dc2c783f926e2496c40481830f5207e40a08ef112d252bc5334693817a0c2c1e383a102d22532137c26f017a0c2c1de83c707422222137c26f017a26c48738692936302f42d68d728d2702f418583c702d20e8434995450cd705a4335494d9436177448848dd8a620dfa349c8f10c22217c408844111b909be05e830b078e0ef41d08169016209bc95885db12221a4c494cb89131228cc5d34911943625b455392191505237653e946312d5228627e80df248d22262ed85f70c22214c78c8889174e262454d8b88911317dc7f646938be61a4c4c283f90d4b065492d4693a95e11044448b9284df02c4305826f0b22517ca1d9039178a13f4a8b426f8bb617cc349861110a6217c78c8811255e09bc5c446938bb6184442f881104de2a9a335c911088115fe7a8885486174e7cace426f8882077c089425daafe067c0cc8e5301f210c4044808f0d2505a6a9290c50c1622849ae80bd04ba09fc5f286090862509c07d815904de068c494808d005e00d48a0927702d24b447d1866b270d09be12e8be5017a03ec0ac860b11424d7413f86090862509c185826f011a4bec34f864511ba42ac7d187352b724e62185c8a104ba2f9405e80fb02b2182c9ae86090862509c18592fb226e0d94a7a86f712990c2e9a680bc84ff07ac837425da18a02f412e83c90c1622849ae857f074210c42ed875f25060c2c6068c0b15b21164562425d817a097486280fb01fa0bda12ec0bd21ce02f49a6860b11424d743048431017a4e2c12e86a5117246fc37b8735231a09fa352d055125246fc7d195772551097630588a126ba02f486280fd01f605643048431271609741b294f50dee1a944a6d3990e691a9686288ab0c164d743048431271616b439685730d4a3e8c15086710a1626c212ec60b11424d74304843104ba4bec9f2825d016217cc05e90c511561824218938b0b1e356c2ed8611129a215212ec0bd218a22ac30588a126ba10c449487290e5a09744dac65126a926c680c89559d3e2b724a6c7a9158a28849188974927b09f415f49299c462eaa46ed36f0d3e005c043924082d305a40fe8c1306c90a7e7028c37053e39da450c4311ef602f23becb0b130a488c5c9467788664d8c206907f081a0b2c06780a90efa0bcc3378677002d1f26776893311221ef45c247c1a80a2532074c0e912511bae78d86488a7729144508b84817b02f43a983330772182c8ee8a3486b310049a99482817b35fc30580bd0f0a1d7a05ec60b06b214ec37540a985a203cc25a80bd01511bae2dc8d728cef03dc3e0435986660ee4305893d0dd614442f5948706660ee4305875f273e1f24389846b0d4e3e9c0ba816106b219dca7384b5098212e400b80f7025122ee2f988ba8f9326a446e8ded12a9012e02582970f9209ca4d5c4fb14cd237621987410e5223724d4c6cd0e5a54aa4d0d2fb0d81260e80e93b292ab1944a95494d9266260a49ed0ff0ebd0d4e1a989a8925b037c4dc492ba7922152486cc49188a3a84829893c91d739bc2a848e7891e3b1246ecf7526251f9e305850b0fcd235e61d94191cf11a4e7a3869287db0fb46f78f7491ab10042ee82068e0719442898702918f461c83747038e821c0c32844578a2217aca7384b308ad22ae1869397261109fe13f8f0690bb101c9d3482181f210c4165840d1256033c97f94da8f9b1f3413c477d85961034927469780d2082a30ac2d11df9166628890ec87731d5430a8785077112b64d5894c87730ee41188047137227a49578f1910a6176c2f985550a7618421dcc755046218543d0804710ba0ee42ed93d910b2208442a8f2b0f5216642aa860b0efa1a5c50d84db24ba0a1c93a8f3909e61ad40a080ab0e0a417c94f846514f612b4555477d8bb64f6432bc8551e563bb454143b9880e176c9ec88550cae3cac776877d064a0ee48bb8a8314364c6446a81410e0a3e4455a477d8aaa182c2da859903761df44558a99031a344a455d4a314351df62ed93d910aa3cac7768f0b1505185611887a1008e18543be95ab1156231c4dc84190be6077c2c885db07f246b486188092586087c3d494f10bc24d92463c8ab2b564ac446383d903be16444fd48c7883217cc2ed89b507f24f8a455c9b1123a27b23bec60b146a1df42ed955527b11df62cc8f0b0bb656049ec8a1110aa2164a5184050f523cac4108aa3040e082439e873b028202ac35a8705253e417c53a8465153e1404256c07d0d3a12b230ac2310be61e84023877d0c2a56ac455841907f210fc40388091e323cac46e92c3043e) (q (ReplayFast.packedGroup 6 0x2ea05ec15924fa02f205dc333015e08c40aa80ef0176108405e8555038605942018a651bb6552c40382370302299a0b2c333015e08c40b481558bb6056405e927d066602bc11885f30c22217c40888550f5202ec21082e510a6492c07580ef02b2147c05e81c302ca108419980bd038628a4202815482cb376c48a40ef866602bc05d8421017a05640b682310aaa011c20383c702ca163c2ed80ef03ae07ec0478083064e51dc58440ef82b20ccc05e80af0462059405d92930bb610840e1816901de25a44508a6681df108428f85f3080203bc7a641698b2e2c720b2c5db066602f41e3840702b202bc05d842102da0b940c18165231e0fa42244165866602bc11885f30c22215479580bb084250f405e840702b24a4c28f81c302ca45c4382948512be2254415416588420b940ca943d03fa225c4154159866602bc11885f30aaa011c05d815928be176c308885f102205947f98aa682cb418405e415984aa056419980af02d208c405e816514d61c0452b416582ca3a1a12ac159066602bc11885550176176c12a944d089e50ea12ac333015e02ec11881590be61844a1e885f131220440efcddb12f5056619980af0462077c19980bd0bb602bc05d842102d208c42aa860b05ca060c0ca815902ca447c52641fd88420b94a1e819512c505a619980af04621554023816928be17cc2734169866602bc118816903bf165c2c88bbc82d305a419980af017610842ee82310aaa02f4305924b25020b94075885510be060c3d4881128de376c0a08159174d05a619980af017610842ee82310aaa222492580eb02d2270c5d3416984060ccc05782310aaa222433588550f5202ec21085dd05ca060c05e860b29d605661e395dc822702bc0238a82815f02bc05e811302d249f450d80bd0226095c93e80af02d217740ef83bd04aa285c55c815910aa0bd455541df83fa17740ef80af02d22a7420b948e84af077c21b860b0651077e05e80af03bd07f6057879881df22144478f191dfe095a057c5db022602f405783bd02da09bc93e80ef083607f496d88091e5627142c79221267507f651785db07f2106c2fb8333017a05b428f81c303fa18442c7933b0e0a1cec1b1853b110907f62ed83f9083617dc42988551e321ea4777830b044102be137841b2b6609bc19980bd022649f41fc841b03fa03bc2fb851f0386176c86180af1dde08842c78363145e0c2e47685e0815f17dc45688531e3202ba137c1fd017a47942fb85db04de299430841fd817a044c0b685ad142e0c2c0fe453b82aa55821b1c0bd02da1ea43d8880911224dc498f83a10c290c2e2888b0710123cac98f8705215107f605e811324fa479428f8b1508063bb4442888f1dfe20b419980bd23ca176c2fb86131e32070caab81fd04af055410f41fd883e14ea0aacf19044208dc2f040ef817a044c077927d23ca042c0b683c9011e09540aa841b2b66106c2ed90c31dde060c0fe858f13d628ba12ac3c9064a09ec91b82832846005c07992a682ab176c2fb8b15120218442c781fd03063bb44428f19043e107c5c440ef822609540aa80ef0cae08562ed841b291d03be05e92930bee03bc4bc85db2a01055642982571e3202f408985a304aa0854949815501624abc3e4415582aa02f212bcf19017a044c2d18255042a17dc12b841b02aa02c4957952d12ed05561e485ad02a9095e05e81130b46095410a929312f2176c185425586c602f42d183c9022605b40b4860b0cae1f9c3af840704ae02c434490dd203e0c9491b828304a91a262ed85f70c261a2495787b51e56141c7a689688d13293495189848caf0d8c2fb85db0c260fb6283897a86c7182c137843706531d7c3f3426f92021a4a12bc16d0b5a1444302825706fe3eca12bc5ad079205b420389a904de0fb49d7836328e2095c194865121b10fb621987130e22194400d831122aa1acc13e883e84df0fb438895b88227044c21b959c842b0f242078325246e407c1419315002d044e089826e83af08040fb858f259d05567118165081e48742f78215018214a477d81548227182c71381130b1e17dc32b80bd0d26075c8f288cd2875075e2d190ff01dd044e344878b0d1210dc08985f70cae02f430585db0ebe18444298f1903ae02be0578b0a8d1302f432b81651d0e1a4c05e865702ca103c2d1868907920c949a395628f17176c4e241138f1610dc30280bd086617dc32b81650c16176c3af8611240a1d3442a86cb1e5623e49db87050f363a1c089479b8792095c6f9478b817a4df432b81650d263a1c344c5f70b4643fc4c48ba7243e107c3e04155810e07f2077d405131102d677b8b24815f4abc595404f914e177420d85f725b61a8c0f2880710123c643d48eef0442520c0278131016a02bc0aa80ef0f161e6a32bc94d0f322534517894d0bb61a2432b49ef880a1ea479593cd040d1a2659286891ded27ae20d84050bee184490d82e510aa013c3d494f10412027448b4657929a1a4a273c5db0cae184210cc21909ce15824e2c5f70c221ef63de885e929b25340b495a4929b25344998a6684ab095400b49b192662e9a4a6c0bd23ca24cc494d129174d22264448b2a8cd74a0473e8a2a8b4719ac08985a28cd724a433585f7280924a608986938d262c52488d223178922262c88b288b471a4c4c441599e56168c38281588f33) (ReplayFast.packedGroup 6 0xc2c2ee8113118a044c55980af02262a548d88fbd03b20e8454e8a7b011e08c613d94a524561cbc90540b5846217dc02780db0836088478c88070c9228ba027c1130c16013c1728329016a0b444bc8b0d07da037c2858cac85a3044caa282d124462622194ca5705cb013c1728329114e1a8c4c7432982260a34193cab3244625b2172c0af046217dc172895f144a4af451442e594ce0fd420d85f70c9213ec4038ff11e322a04a4642d193ce261a05aca7d1542488c4b5404f809e2c5405a85f7009e52d40d0c50109f62e7205ac1a1009f0b4402780b52a4214043518bba816b02d451183d9145102d651b931114cd013e16880b5009e0b920f2c5dd015e2be457e8ef70a2215fa027c1c305f2013c3518b24809f177420d85f70a3e042c351804f0c9254840f28807101214040a781451e321ea477782211d62248419642e585a202bc19385db144a0b9477b8a28864f1924ad788088617044c193830b15050c9e2ee88a485a302d40898231051a0c9c20b82d10652416454e432991762c82193c5dd118a4b6a185c11310be20446ed8a8c85cb0fcc31d429b85360b460898aaa8537044c146950316410a360898a8284df108407584f5248d06860898aa6816b02d4a2180b5175a02d452880af0226068413785f70c2221543d493eb16d109be05a8a56847f0e8c35240b5847e09bc2ee83f7051a0a6c05a8b1f09f652da05ac5dd27d61ea442a80b4853708fc13783f70bba192440495210f5213cc2318208851b02bc3518b7884df28bc11f87bd04de29842ed8ef684df1ef42ec8ef714cd089e20c8226847f044c11f88f104624b9c452425d8bea3d2a0d0ca51151e06843d488552a8a215c306423f815e2a52118c1131435068650893eb1545067e6d48aaa82b3410c0bf4139a0664b32089c13920de06643048435121e43149a69291022605640cf80af0c1606840ef85d3046222e482091c507b64b3422189a08463174c0b5846d0a9e1b9c28592f4834341bc08985eb086a18240ac860b03ce06849fe93510baa14cc298850b1eb9068609c906f03ce182421a938b022609fc948869702b243149a685eb015e182c45c850b08da068422192fb207e1b0447541a18c16142c4c592cd061a529414d86a712a904e608981590c1210d40cf928d0271067e909813b26a104e60cf85070271067e0ac897e827305644c5819f046202bc209815920de10d409c93b0833f08c40578413022610d412e906f0342067c09c92fb07de40fc168823f0b521a7a12ec0af02b202c4118948d0be6044c2c790c50c1a03ec07e8853047e20ec837871f0bd6060c0d0869f0ac64bec236850d207e154212bc1a1279508c6a6e927883bf17ac2ea84b50ff907662ee946a82b3044c0ac9525251a2cac5ad91e717910566a92934d02b22c2c5c991e7167d056608984350c12243c86280f120de1a7c044846d047e06644618043048654942f9804701b60c742ed812d09e6056420e81d9164a2c7436485972a32560a0ecc3ff058e1fec3ec8c0882b317cc57a8b4b0b2e050a0aac7e5146d044e089860b20de066421a8609121e480440085ef02764ff429485d51f3647849ae413ba81204ec0cc89a30d3d04ee2188923045a055c0ec85cf24dd044e09d8113132205544888b2882ab29ac09dc11302aa056409d9291174e26249118b148277056408985d907ee04ec02393eb0f52202442a81df2a523bd45a941df83be25f209dc15902aa068c08990c50bb204ec11893eb0f52215477a8b2527d61ea44048fbd0bb248641d093b50ef908c606d80af25e654540dac0af160104ee0d1813b27d61ea44048fbd08820e849da898482b305549488a5702b2011c08989690bb257a41f9885510be1ea440881b482b3044c2ec8155218a068c4b4815904621104407882d2bd108c61d093b504a905660578a25147a05641fa85f51dea3fc442f8417102228e422083a1276905560aa8113015e02c42f985911cfa21543d4823127d6489458041b5aa5206d2118c113016239f442a8f2b237608c20aac113132639f442a87a9015e25a49f58980827702bc4c04113aa4a48040aa825d0276044c5938bc323ce2d52089c5dd022504eea92825d02aa480409d8bc316aa160c5d4413b84ba055486280db2a4a011c9a6825702762d0212bc5f32a4a011c1fe85dd269a095c49d85830a022ed212bcb4d04ae2ce212eca6b02ab549402394070bb24314078906f0d3e02240cc84350c12243ca9280472402230c0aa4257882e13ec7f8425587462932118c0af148507f69fe86f882b3258427e8a3c8227044c0ac8597177905662f98113218a036c9a68159046207f458f8143176908c65828143171507f620e87e11651044e83790c501e21a7c04492910332044c023815303fa41dc2138609121e230c02391c10b820ea49f441fd8226011c0c0c15302d105660898047252205645778b55169a17cc27d8f4d111e20b43068597168d05663ce8159169e1c3c2fa84fb292905660a9953c82ab05648dd888f105a0ea40aa41698b2254f20b2d11d27e504ee5c4831d027505662f9920c82ab18347f5859114b9044e12e957f01f2067c0cc88c3024903de37b942e81df00cc1b240bd8806547a05dc0a9051a03dc46191bd002d02be05d8333015e08c402380bd0be62c8455540bd8666044c05dc0bd0bb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x570407a85012a423d245b440f58d4e182c3af85dd0a02184c1c08ba715b22ec434e80f48323107c20d8b888197013c07180d11e0a10cc16580bb0bba2acc27a81910812524c00e91e522222a54065826f111e20b412e858f0b2e2ae430289a90a224c4c3a092ba84df113c92e4191809e038c0688ab309ea3c1405d85dd0c26215418380e3009e034478280bb0bba2acc27a861310be2044553860b27863ef455a8a9d22da118c82c875f0d4e36a423995c11d9d03d62398ece81c7013c13784291ef63eb435380e3113e2b42071c04f04de524c05d85dd0342042c1fe80f50bee064421085012966184c07380e310a6215478c8237122e087a0c8c5f70bba23dc59f8501280e06443098b570b1e165c42a85eb16b614447a840f581760ff4027826f08523eb435384090892524c2ee84fd0a020c5c2cb80f4862f09bc027949308523eb420484490a0213f405d83fd0d4e177418b80f581ea2a746d48a7b09ce2ae207ac4291f5a1a9c2048449240203d45e486b50d923cba18bc26f009e10a47d6840908921a9c27e8501017617742f9860d10aa2164795887124ba1ad407a8a7b062e1b2455940f5a18a41bc49f80f501e2066434f81ed03d208ec486804105e113f63538a8d159641bc900893f2a9a2d4c0f68b5b08e6165c76244e784d63c34700426f89ce02ec2ee84fd04de2d1227ec0bb09ce14048e144e78c16139cae78aa689cf02ec4eb8a8d06522aca137c26f174d118e9a68ab920b22ad2183d03715290bd628086128197562c55a40bb8176471c065425980de465a065c0cb009e02eca498a4d146e033c52f84291f5a2884353826b0d3a38048f792dd0249032e23182f50bee013c0658a6709f60ffc02780cb01761024a4991f314ce176c21291e50596033c42193dd05da460c35a83ef0d4e297c6c280db060e43dc12c873d121a494c447858f0d86201217ac04f01960bd2231c04f0176032c8f28a428177013c7858a570176118c2ed89ab07e652da231c5db01760fcc231860b2b9e283c91a8a1488c7013c17ac0d1143502ee52180bb05ea19dc027444f819e3e1217ac7a105ea299a05dc04f0176286a025c0230095110e2f189ee86cf0a4c1b343ed8bd657421ecc41906010ee62fc958286c7177c5d7434f8bfa3f2a198c8ab23dd0cb620e8a1c86531d6c2c14327a8724d2a12cc2592a190bd63ad83d885a3102c307429b8bee2f1a146c7a11665068616b81a084630ccc1dc413d827a0cc2061c30d01850796261915e836b1d54aa440bb81a2011a027c0bb036a17742f581a1009e079458b8b1b1dee14442d6857e83cb013c05780bb053617dc0da85dd0bd60684280861310aa1ea479584051f5e49d4143873b0d6a02ac0a0870520be0794437954f165612dcad841e5817617ac0da81a1015e07942d68afc809f068458e81b5080a0a6c2fb804f0bba02ec0d080af0a02165c17a8faf292a0b4442988550d6a1c140a08f190f524abc93a80ab20be4114580956d07822c2a0dac1a1009e02ec9498a2e834306841468231131a488c5dd41a1809e06842fb81b50796023c14685dd064e13cc096812b0156036ca4187a70f523c6442a821d0c22060c9af43278bba17dc30988550f522354a418141015607dc6c58124851b013c0d085f701764a4c4d594b4836b02bc11881b5051a24cca078ada851b02ec057913e846306842fb8b20836b24cc5b541439f8a4032089d045248647546869412817702ec5948143022617dc2ec80bb015e25ec2838f171601050e11880bb036a501c05d8a2e8227044c54180bb851a02bc05d81430bb22dc48dd888f105a3bd45dd41438176050c2fb85030bb2167463d430b848a1a746aa4143815e02ec281859d02262a5478293e88177050c4c68143022602bc4b689810bee02ec4c74227992639aa0a1c04f238e0a3411381430b3a0b96a038a5e851b24cc5e24227815e08864998b7883af56541464143809e471c027822702260c2c1e5808f05ca10a422483e523da100c2ed8143044229ac5ca82d1083e075a110c5f723764fa44478eff27d626aa0a1ca1b156a054c8e085c102860882172c5db022602bc172430b815e044c18585db144e100c2ed8a1b2b2a3bb455a86bb02a6222c38787ed242a3e4a185c5db05cb289c54a41d78282075a168c5f712561842146c34f156908c68e3804e844f013c8e385db022602bc5138a95156a2ae40c08a1a84432aa450941d983523cea027c1d9162a0764089804f2a8a5012027c1d9009e26220ecc22103b2106c2fb952c83b30764146422183b2013c4bd421596f246ec5e241d9842a068608995a4817713d4ac5404f809e044c05792851d0e055c0d095450bb6076453e8af7161a2c3c8dd8885111e3c644168ff50c262bac27980ba83b326c40d0c04f28920f9c74381572812033494285ef0226068420d85db0442036cacf924709e604b404191a5021106860898a830226013c94285db1d0e055ca0480cd03b202bc77681a10462223c387882d044e4c820ecc0a92b3e0762118ca9123ce1e82110cefd03b3005c041812483432ab48f38a86809f013c0d08b15009e044caa294b4833748dc05d40b5811e0f0c118404f833602d42fb804f01b6106c1108f192165066e146819b016a044c193419b816a013c0ec841b07ee17dc06d8f1e82b7066c0ad41d9816a) (ReplayFast.packedGroup 6 0x35c118cd2d2b9908868378199086a43142f4860326a24bb490980a70baa47841c2851c81af0964168822101ae16c47df852d0ea62a3454188691565035e12c823104421554ab38a8d156a1d5c287879715562ad48dd888d0fba53548e08141067e21e460480d7150509661688231083617ec11085e907fe0cbc0b385b12426412429680ab09e61d4c21f8807101a3c643ca821f04b20472197c2d1046217ec3ab841b07fe4e5421f950916ad0b464b682210bd20b442d88fbf209214b4279875312fa263c8bf8d5712f50b4611882210bd2106c4c8897d131a1d5c28785930f2e47041fd814124d625ea110c0471576011c1189339086e0ffc19982d102ce06d40828b5d2a6608849ac83a127f61ed42178fbf165a0b1c9f7932f06720cd419b872b193619cc64e42d1808e0ccc7dc8719036a011c5ae80dd19890a163af826f803226520d2d2131de6059c0ad8529034a07e402e909c84bb011c06f80dd16a1095e0238b5c846308c48a48b450462452455382312292095c06e82310bd20ccc300825d02ce16c490990491226131c082854f197e32f4354849d1981097612b80dd0666454c38c8cc484af08c48a489888463011c55d804716ba011c0da80190ea608c49498fbf04ad08c611881b484af2c4c4348ba48463011c21080dd0bf600643a983ff17662f448dd8429110a224478c87df2572088c5cd8183078237dc40182c71e162cb2110c41925d64d6210cc04717a106d602389948303011c5d9416f808e2e920afc0cf108503d62da8ce081c705bc07a40c38e0a057a05dc40d049e4a3c85f9298808f011c57940af87ce3bf2027c3b10881011e3aa8047290e02eca9291c7009e102406782cb0cee0bcc35a80af0186176c07181810eaa1ed442a8ef71522546c5af40e3935a27742fb899d2b25030e061804f008e521c3aa80cf0596102417986b5238e038c2ed83ff0e7a4bf453340e3809e011ca438755019e0b2c20482f30d6a17741fe931d0a35030e3aa9487238e02ec4d38755290e02ec8e38047009e549406782cb08120bcc35a80af01c610a41f786770cde1bec09e831b05da090c35e83fd036a18144d4800b1ebe0dfc7f3801b065e088410c8bcd25f2030cacf901a84330ff42ed821902823a2c65991ce84432794a2389ae836b22ecac989fc81c717cc1378faf134d02be21480e30d9a0a12027c04f0eaa02bc1108b00809f013c28084fb1775013e3aa9487008e471ca92804f0bb63c1430994170369013ea4380472a4a013a0dad4b5145d06067c38a4282ab0efc8e591b8809f013c2fb8352809f1d5402794b513a1049ea06827b117d038e1658409279e210a023c0e3038608c409380470f422a5448e8b78824f060409380e3290e471c0e18231036a29bc1288154836b0604a4391c714ce176c3aa8a37120e286a0c0c0e30a361ec444887a910aa1d542ed8127290e070c11881811e9a3bdc5928251179106063aa851b0f5221542ed8ef70bb61d5478295310c21049ea43875501c6444c8e38a37290e049c86280db0eaa038c8e391130bb61d5453386c904ba297a093c0e3290e471c2ed87552226049a071c755030206d4023833304ae521c07182511411095e0da80470666060420484290eaa02ec9a6906f0332182448790c526924e341f786ff070a095a0dac1b513b606d44dc891d140106d63aa80bb290d06061a780470c121d5402780af0c160604168852b0b6a1c64a2c8cb31b7d06061c08755009e02bc4ce834f008e06044e8875501c63bb41638933110a219c4fe923313c906061a780470eaa013c057899d03022664a0389cb0eaa013c4a785070c1627242fa94f301c21b240da885313fe1ad47d28e10830324cc3aa804f03024a8c4ac434f86a60e042ed834e87031d5402789c113a50d4e3aa804f06a50d3e3aa804f120e2802194d52f2a850c5e346839a83c31eac3d181e08373016c0dc4307a55e2e4a17fc3d301350bd6257834e84bf343412f820e85d3354c4588ce084533bec8fb801684334eec99841a1880a062c287814b1bca41e43d38f191076483c10c9244830322744cd41698b1e0ba2032c47b12a2019411440e98b8a13a2071c0bb01c6011c4f18821015d038e05d860901d23c2c41e84d51d0e05040b480e281d354940d080e9030202ec50240e98176280483783ff0bb60ccc2f985550176182c27d80e92bc217ac30484351c1212bc86280db13b6057c364870509de3f2439d40e985ea03a212ec5970772209412e40e9a18a03c4837884b08da10d4304890f0356230cae983ff0666155405d89f513b60bfc3648409089203a41c792cd036a1b3c35a8635204e1c5c82f42f5aa4a068405d8a0101760ca44ed426f89f628020d0c0bb134d049e50d9581146d03d6a2483e31d0e033409340e9884e10249c090c90891038e4ea89fb23ce272a068c0ab0751032e90286cb001502ee05d85dd009e032c07180d115562eec77b88551f0e19dc2048b7107022e82071c0cb017617740718b4b120e2eea071c0cb009e038ca4984291f5a2d2c5558b8d15ba4cd479f40e3819602ec5a58ba106522eea065c0bb0bba013c07180d11e0a032c20482f51f0e2152065c0bb0196068408580f501d21404a9040e9832217745d389191712140477b88b701d2491a07ac0bb0196013c07180d11e0a182c8b6875f1ff2)) (q (ReplayFast.packedGroup 6 0x45c09c91290eae3d3444888111f7a2a74284819b08b6059209cc3f52ace44a454687570271045e8948a9481cb45a48a7906f0232066407240b58c02290c0b38a37229e286c20d80b504aa4a5408b871c816b290c0b38a370c020b5c28480b508b6288497086a714be1c6438e82450d3a37d20b3c6bb0eae1064163820d067629344049169045e0fec50d416594f60ebc0eb41398e721dfa072d0c5086a04e2057c167015e29bc0238bd30c021d5ca038117179d02be023816707e6042c0578a71165a250c51a8229157617ec44c892517362d748b6825f1796039492440af815e453c8b4843520de43140cc81a70826046409cc165027102be0b382d90c020b9428486010eae116c0579407165102be300845b0eae02bc55a81530a1e47042f395ca815f1d5c1f9810b083617ec44c9407015e24dc5e283af2286039692d8c1f1012064c07242e58a121d5c085845b06162ad40a9850f23825354172430b8eae17eca038937124a2d5a16cca2f0c021d5c16c8a1b22d2453c5268a3728420b6e08b8a6a85b318043ab85090836116c5358797075e2884047919882d31c3c0b44229aa4a573a0b3c04714862e045808b8302ce2a540d3c90b20de43140cc892f04760224284812c82cf011c5c186010bf62de40b38b7d0a1e14242f18b071ae2201c78c87ff09c24b020b3c047022e2e0a0abd18d20a1045e284845a8183106c1fb95da815f2e548b68ae680db02f4058920100da01bc14280bd016216bc2ff85e90c561d4c8ff84f31e1602bc79a81570182045c1fc82151e022a745418a95082e0e8c16d4117a2a62a9c5b48bad162a2e245d3819108060c748dd80df0bfa2214445888d1e321fec3f687950446045c0c182d917d607ea060d4090bd207bc1e788790422021c06083e5045102bea7690b71a4101b605e80b1050a059c03685af0bfe17a431587531e1602bc0ab81a705c3454c78083f90429069e05e80b102ce202a0abd0df12da26244c0841b05c102be0d494ed0e6220a2036c0bd01620a142d781570bfe502448980af034e07fc1a786a7055a01b46b990a306150d3e05e80b1050a17fc2d78f0b02ce50240ab80af034e07fc1d0834f0bd2244c8ff9429098e570a1a9c5fd15e10d3e86f896d12f626244c0841b25290c2e6b6849f17e5085620d843f100e202478c8f2b15020852141c0471025059e0b385ad281207e47e380c11df502be2f78529002e02bc109427785420ce2137c04704dd097e023908e847f011c5e0415782ae06740fc41f3959206d20d2cd6b1ab2342c6ba95c304ee35ea0adcb47165e0d8c59b413b808e3a1200cc0470031035e0238b9a817b02f490182d0817b0d3c8a4815b01ae04ec05e81a5152a17eca278b78834b02f44c0415b817a2da2088c5df291d02f606b80bd0ea6455c05e8753069e17a406b85550c0210cc296912f116618b42d886cd0d96044497d8f0b2812099c44d86a1097612d443c815703e207cc00b893d0eae2e8458a830b15b1044606b834f0e3217a42aa86010a5a074c459862d0e561944785940902221a9c12f815b10f22f9c0ab81f307ca478414194750ba9056e266953a8223502430085e9246e0f0c08885d5097612d45f3815b002d02f61a79149017a0d3c2f480d70aaa18040d281670b623efc779921320920fc405584f306a60e041c2823f06ee2a0a11fc5fb083608fc9d28b92870b13cc1bb897a870306941a785e90b62412427992131f7e059c30080bd01ae155458a83778d760ddc263854e86ef1c14803888d10e21ba4361942d1fcd0d4e09d80d6834b0d3c30080bd0bd2035c0d2835306ee04ec55a4377a3762244408813b1f7a2a721a9c3ff0bf60d4c11f8b9486a717ec1ff850f0bbe46ec44288910ffe204425785d5027a251c324823f16150b864c2897b07464a520d2c0bd01ae26245d691bb110a069409d8aa6834b3c645c495a12571056e1f28282817b0d3c06b815b069e0b840d287191e1645a42f4837707022ad438780bd04be56546f440bda2d22ad42ef86bb0c02035c21585e90aaa09ec1e181110baa0d4c1f283e7072e0a0c41f83190d861d0441b80bc87031aec2fd841b26ea466c06f85df17890dde5418b2908361c3c9b641a5869e035c0d2815b8b62056c29641a5869e45a455385fb0c0217a406b85550e322eb48a98f0b0a1e177c8dd8b15110a1ffc25785d50222097cad38ad8822348dc13d83c3022214720adcef307ce484c0ad842b281206943a0916e86a72f9c2608dca85c30d3c8b4896d069e3c2c30080d7085617a4170852d0c5a1d3c2d884f30d8625ec4c885df01790b861a78f0b1312106c2fd80d712f61aec1bb83e507ce0d4c2d8815b242602ac1c0897522864964170438187863c942944353883644844c888850f2e3c641d7835312e90dde35d85fb0c02035c21585e90aaa2f9c7798211015626440ab850f0e1e177c8cf9357095e0b14a7b85d486a710ac13d83c3072a0e5c0c187411ee2088a1a7c0471706011c14292930e323ee406b840b23e63c2c545832f2b4e0ce60238ae8866f4ae4552837685b70ffc16d843a865f011c5964285808e0a12110c0471575035e06b832f24062cd4197855504420cdc197920301ae400454a4337865e480c06b8980866b17ec9ca432f81ae0964168c0470026265212cc0471705035e2aa80d70442) (ReplayFast.packedGroup 6 0xf8c9c946578cae3a7c46f93888d3f0ed41d68b888d270ed41d58ad48d130fe49bd46738eae552a32bce9f0cae126c2418c568caf312c2478ea28c6320cc85e845e8ba3179caa391a70ba2468a309d10523fd0b3e30083eb05960b3c904912e8b23096ca2b938e89871804962417d8a2214640be43ef8eba3fe20a2c40f17ce0514862891b20dd0d6e2f188f2864b048486242f7833208a63a98c43146906663a99279023254947ef41198c1210d43a9874f0d86085c7fc8a350c26035ca9293ff1bc2101412b832f01b61ac4163841d0fae0c6c18e83ef080e0962073c32710fd010e35d8f88808301041928609086a5494862906f269a480499a827f121e4e2c078819903ce241408c880101ce11242d98409118611b402194b9227d0466a9283251842573a020c325018a182421a90c520de243c07881990eb208a402083c705ed010649f906f033243140788759120a54949a6933524020104100803f007a243415c835a808324fc11483ed20de066486280f10eb22414900934d2a4a10d4304844707960d6c4868041007604b425b84c50986526c2ea81190b210fb6a9293c0864b242c862906f01e206643ac863082c71b240cd40c5847e18ec5d083ed047e083c20c90c501b6180c21a890f20de18ec0628757064a17a48c495c707f23c3c80888070fbe195c0cc816310f621e232bc9f7145a271a192c3ed13f208fc2848757041e41bc86280f101b606643ac8bbb0832297c3f09199163903161f6823f041e106486280db22d248cc4fb87570cae03144cf83250fc2271a1f6c23f03860fb433980c50cd519ce5dd823f07da1d5c83781ab041e106486280db0c0610d448786c914be0fdc192843f100e20243ef87a91e56411c8818b190ce649721f6cb8d075608fc1078419218a036c5dd875707f21b2480888070fbe411c58e918914be0e2411f820f1ae210642f18757235a113440486df0daa33dc6ba94991af10e26284823e864b08fc4698603085a08b40d5838901e2212c8b4820f13f21d5c2f183f708321fac8d6919b2642202435a87050f523794143814107da0c942068ea887db0fb45b644038d76100c20b83ab2339058e48586030bd23eec0b1892f2aa519ce35a83ec8cb7538c17f463b8eba5622318c5090cb5083e107958887733fa484f9564841f1d7405c415b9462462457640b98172453c5ad8b4b229e2d4c837818308e613dc284830b01c902e605c914f16ae142482b40b9877219cc318914f13b648cc31d906f0306147c318914f0d121d5c51b8603229e10d49199335218a03c42f6906f035a24fc48785e9017221ec86583d1041e050401f803102b630f48c681d68d130fdc5a58b3f0b4252ea339d14f16b50ee62aa851f0c62195a0cdc19b10820ee2335d2330caf16dc072463ba29e2d12318d14f169648048a7863116b611cc5a94631a29e41bc90086970c6213dc5a946318a1236720f0c14903c20a1a1d2c0d7074a096230ac32f048a0962309c2210b3b34b40a74591827a0fba2afc5e3239d0d1e796925c812302441a343d988fa0c9e31a8b90849f0c9c26a41d58746140c075828c8363157c075857e82e713540c083b104b2070c2c8859d0742004c0da875f146a075419781b10442106c894948f029e177c0b9821883ab0c948be840d049e213c38290dd29be053a0d8c3b104b2070c1d083d9036205040ea861304ae558c4548e708c271064a4785e30c26053a1ecc42d064a40ec7c18257072a09a48d682c70d92201c3ef83d8836306c40d58615065e1aec7c49551029d185611d884f27ee053a309c40f2a1d184628385b90bb234f411f460f9e7e035a306c5a91ba60ce2305c5a90b8a39da2fbc1e9167517d606784d90cea526a2d3c5fd043d00061b786f110ea1c94000887d0fa63a0a233c49d0b4e119a2f9c601236517866dc85591b4117766ac8bf328d20a5c9f286691a91176e30185e9258e34c425d887887db14241f64047808e29a22ecc0472ba917160238fb88b53011ca6545a5808e281a2d1c04715a5167602393408b2f011c3184591808e40d22c1c047172d15fe02389b68ac7011c4e7455f808e276229dc0470b4914ae0238b608a37011c5c3450d808e280a283c04717a5140e0238a928a03011c4f944fd808e2e7a27dc04715fd13d602389e089df011c5bd44e9808e2dfa273c04716cd138602389a489ab011c50544cd808e2c8a231c0471625113e02389bc8877011c5674413808e2b0a1fdc04715ad0fd60238a5487e7011c52043af808e287a1d4c04716850e8e0238b76872b011c5e54385a8963cca1c0c4091f150dde3ab8b6886c71d5c56c429d81f60a721a7c84b1ecd0cee300862f115e18b219bc5e91e8a01b2185cd11297a3672172cebd12a2350216cc0e90abd09c639693a884bf180c1c4923911c50956784906e845f17f451f420d886644ba0ebd22b0d4d069e1f190f28027011c009419b8bf2143c2c984730ac1059e0238bb882cb10a47d6414f808e29c20a2c5e92535039e0578180816f065478c87ef066d027e2f1875707f24924a3f88d1298a201c40487090e1a1adc3ef82370f520a1c0a2814f067a1fec04f80b70f121d843b1886101ce1b1c1384139a3b6087a08bc4730b26367a072c5e7119502be02380af016a29c41149129157502d605782d70826039430083f5016a))) (q (q (ReplayFast.packedGroup 6 0x17e427f920f0ac2139437441638082278c5be85c50e3234b4a568a4302f6060c202814b1bca1e9c41d875d24f23ff40b1871f0e6e3394356819b14a63d542fc8b78833754742bb866d1b31058e4f18b7d1a5a290c0bd941082a31d74aa34147a292171208bd32b0b8903c64c080df0bf22df428785df16e2164c23988630342114c58089e329262d8a020c5c50c062df40208431229e53e4ac3822d13022de452980db030603c45b8806508e613e46ce81170c4a0ddc6d540f196e255cc0cd40418b8a2df459a8041252e4a44a5680db14a6060c5b8816316f101060208a43100201b2020d15307f217148b48b63083a2df438587070bbe0ddc020898101e23fcc226814702a2201c40486b70fbe1ea41048b79015a1b24070826d060506be1fc8377042903f65be915322061ec444887a910121e9c78c814b07ee0ddc95091ad1e9a3e249de839f166a2c0435a8b63085644ec13d8f7d035e294ca3c8a9501f603f47da82fe835f06bc322959f16f23c04540898088ab1d5c5d34061a0de0184862444f802609621a5ca19069510ee0c480d68827107c3fd82c527e90df6214860523d21d34361871f06fa4c9a208c43313690fee053853c85ff212c7f1801681f303e4ae6826f0c1210c41fd906f02aa0bfc8c2844907ca0f9c8e443fb962241ba1fac42d256a08b40d58f6287db56f423e43dda7a6022408f918287b70adc35343b3810617da1c6c6f90dfe1bec3808c5486bf0f2caad43259b9a39fc36a8e64862b1a647e743118316063454b422384460bbe3ae82df8c02551a111c2df01360b7c111917b084a3ea4a0f83150f0a0c4426a82ef029d0c461c6941f064a0c4487586a711910b7e11187850ea61d0416f838d0782494c1ed835e85bf0b7c6b543af8d760cba18ac15527e10b7e1d0809b02aa0ce41d78e53044210941d0844907ce0fc404d8753217644ac1118785065e053c30a87310e82141c18a8f4d0d76036c442888d1e321f7416f83dd25850ebe3c2839984b213541d983388227044ca074223aaca088a1c3ce730daa39d2188c8d71836302a111c38704460f043c2842b075e0e64223831107b70fb426a404380860cba1ccc3af07320e1c1018223077e0f043c2917b064a0f6c1f6c259228e0cba1edc4f50ac6044c6f543af870e088c1e0875322f61354177c7531ff254942f183bf07421e1412c83390442141c30a82ef24f50e661c382230732559410c87850b8a1c6410183c102f6052c67343a982962df21cfcae70e1e2b421ccc2230782559426a4387aaca0d7e8e3814e86230b2c1af907f1fc20e1c195958d062109160bd8719008e339a111c42b2256026c111875d029d088e04d82230eba0e52111c09b0eba42ec19782451a7640841f8842b07ca0e641f3864322aa0e7c04d818301b60ea42fe87530d763d34442888d1e321f7411183dd2b5a0ce21d4c09b0eba08821cfc09b0eba1e1412c4245813610ac895878520420f942048397073209ec18695d701521d741cf85cd06720ea412284fb0d7635dc6a49431299d09161d98d4b19b209140a48a2e875313d4a078562873f23eca00875902490e0e7198de7054639ca1b3c32f281e09621afc42b23150c96209844f075e451c21d42f788560e7a128c3d104a10b9e34090b0853f31fc0868bf0829b05240a68a6a84cb0f141af425ba55643e2000c6830001094638c817b1296437c681423bab522622114c411273505be0a584ee8233148c23340f187ee1f54a9440c7a18a0464061816f05ee036c061952502320ea436480c708c609443ba40c7818628d486280f10232030c0b78f0b07ea10142f180410a02549421a906f04b61ad4114823b0bda3df406385a3079a35aa12dc0c32a4a0ea43648f2f04a313dc27e423ba0de3c2c1fa83a90a02033c114851b266a461c6ac845504d6335c1fd8149275a139a114d49b01e23c2c1fa825b1096139c7be8033007a05241fd84fd00fa2f820ccc3bb235d04663ab93250187109c304952520de4314061933507260bfc8dc8751081249b4965832e818708ec11481990b3a109c788906f2a4a34b408c832f1f5a3dfc12883a12bc209642f180d70a0e13547ac81490432030c8c94229a18a03c48378609084e212c1df808b2962195208cc229023108ee19c90c520de182421382930c1e0bfc1738409089208ec966838f0e1908ee213860f0c1241bc862829305fe0b9c204844904765494849911d202a1c5c38e90f7222e099401c8033053e417c2e242ff9f8621ac3a842e785ce183c14986a706cd0b9e173906f218a46140cc832e85cf183c1498c4307da0bfa11dd52504764ffc1ed8ffc8477183c149906f2a4a1824213823b15820c9c1ed91d5269e4b341738f030c990b9e862906f088e4614a7287348477183c14990c501e2109c304890f20de5494204844924c63c0c38681ab10960e3c1c1823b0ea20b9c99b8ae311060c9401a80311eba182a386c04107a5183ea92870d0f0a4cd4307471da9de2b8a386d52504ad0666a928257218a036c0cc83950d921dd427b80c482331d4c08c91588e1329ec56c8acb0ce62b92380c6ff091a31a237fc6f90df6128c2458c568df7129c25288e68c7b18f41cb46f998a6317c25484931d7d1b9e6d786d51b851b3e2e590fc8d271a4c56c46b3a0ae11ba358cca31d211a9621795c48d47) (ReplayFast.packedGroup 6 0x507c12b8507126a1352004c019036a031c110826b072a17f412c83ff08523ea40a78293074a035c18e959109aa002419783af0c2a026c2af81130b8909ae1498429003206d47d480c7080e17c48f8844b044213540a780d7083e0624164867704ae4f541358d1d037647a430286c30e9a1c7cabe87f10fea1ea43f19275060202ac1629300859300640da80c7085208848f884d50be2035c0c4841f1f52053c20285e3065e0ebc16483950bfa087c83c8a3f0f6a050410c8f2b0bd61cfc38282df23d23e9c365846b00150b7e1ca822109aa035c0c481bb2b821842164c22109aa035c0c48597052610a412b93d504d60df469442458b8a091203bc07706710a4620d87a4851f035c26a83a704b10a36836801684db461c804423f847e1a7ca7089f4847f1a4c4df423b8476257203ec07d000508de1c680028413176426a42079d1e000a101c657000507ce48680028367159c2e08564835f3e6c03641a18c2a0ce20cdc8ff1bc9066693283e0831f14c495641699ae21b646bc413988363f5440388091e3204e20adc6010b560dcc0d681b30b3251d209cc5fd083604e496040c587760d82040c6b50da21b9a001c003010203144c640818102056c58e4081847e02048ad8ba082b708fc0408ba12292297c2f18003252e036c43184ff177502060ad87570101056e0628003847e056c1778ba11556056c0018b1d083605a43a9819902222ef20b4c2df047d000e11f86012312297c0f9800282b72aac5dd85fd131a037c0ad93751741056e11f85e70c021d748a48a5f02b627e48fe818f22e6244c5b88bbd02d22efa0adc23f0eba26345dd8aab02b62a6c9fc8b8d1ff202c20adcaab047e452452f875d2aca1c7c4c681af16e210a43da87a9254a49d458e80ab02b63d4c9cf415b847e452452f87b50f5249d4055898d254a2c74555875d2aca1c7c0d78b71080e162c7f441518ada16da040c98d047e35fc0408bbb09fe35c2001c1510006066a0a8c23f0c020314555815b02a22e82001c389040608fc8ad8ba1034206645df80030bea4abc35a8bde835f19e43d38f190fde24e45c68ff9177e4fe45dd41a1847e17fc2f3850923fe27e40d78ba1238e551c52f875320ae2ef40a58f8903421aec58e41af847e17fc0d781f38ea6551a0d7c23f0bce14248ff89f9033203145de8aab03422c7420d811083432ef411f8509231217d452f86b502963e220ccc199033703145554199847e142482b8bbf0bf608fc0cc8a5f0c020fdc284845b13f234d40014199847e1424aa8928516e227e482b9067177d05be02384e109ea054c2864047808e05bc1f9418f8c02063a0c9c601081a10d4030906f07ea29220c7c5b11225000e5c680c5031e000a0add1291639000e1b5815b1556064c0cd80030331066e0c9841b033628bca4785d70bbe240c52d419b86d6000e8948002832729748948b1a831f2e34555815b0eae10dc785818f015e0ef47a4819314ba2d2499489408327064c518867314b1064e16b8002831f3c2c16b8aab01620664001c5e30bf6106c3ab83f9274610fc344919b2642201c40486b71e3208dc3d4821f24ea064c0c7809d004a000c48b876f0ed20cd406f82c909621dac3f486f5067a0c8a0ccc5fb0eae0fe44b28f2101be29620adcaab0eae106c0cc819b13f206848d68649123e056c58e91891e9228ea0d0c8071e3251e45df419b8eae0fe405885fb0336106c3ab83f9267a51e20cdc9571e42037c4fb419993f21ae420d875706b63f541fc81992a462c6c5b78f49169219cc5db41998bc60fe43d48207076a0e840a0875708360d6c7ea8b1d26522b340cc8b7082cb109c30185e70eba4e843574147825607ca033c06705223f0ca4591d6803f1e1c00f84b30a8504f6a49814703363c2c09e81b5003a1d4c2048165035e095c110814f01ae0ff42f181a1072906be3a98409029e0e547c380d71aca08820b2c75308120fcc281852b0bc610140b2828d1f0e35941d141658a561d4c20481ae828f109c0b282930812438c2248609218a509c198814682cb059419c41af8746068660c84ff0d92476405591651e5d066e168813da0c200268fc83cb027a07bc0fa86a70672002487b84510a9e182a004c3cb027a1a9ca49800925ba403209ec0090796524c09e80cf024a47bc353860c827b002406183cb2926033c092925f0335002600e83cb088a524c20481a1035e057c20482eb230204b4004800520fe0a3c09e84c924a506be16580cf05d90686165949307b9066e3dd912528d20ce20b1c7590a320eca0a3c4290bb9045e20391aa81fb070c6538caf195232c40f78119193103c62f4887904224aac02c903c8083171402081631e0203f44c08147148603c44f18b79080a2df46f287a71e324fe454d8a5307de2d8a078c0fd0082058c78081471486171408b84f30bce2de40788a530eba45ca0a3c147008103f62e282ef0083171407e89e322a6010478081af21be2df42ef85e70a1247fc05780cd1d0e44f48248a5328122c0428785fb0ba21aec8cf861b095e135a07ed15300823c0420d83f906ee2df42ef85c5038603f4a478b01231208544c0404186ee454c5be85df0b8a180c02089e301fa3c2c58084030d762d8c919842d14a608b42ca81830cd6066c4c040fd93c6290c0bd80fc8337143c2ef9403110a223441d887116f2)) (q (ReplayFast.packedGroup 6 0x100a03fc13f007e29fa011c475291211d420e84ef1a9201fc34586a100461a2c7e7800528c230a4330802d1f8a305c88a8be90cca30dc29081cd052e0fb461c42978a420dd4341893110ee205c23441cd986648f45eb82dd1651008e3458fcf000a51847e291150aaa443c24f8e431a4e32f46fc8023039a0a5c1f68c8f04961e0c01043ed8976132c2bc42f787921a9a011c0231c86349c6fc8e490cba0a5c1ba868300221f2c3e78fd3108e093449887250666391c377907480ff11d43458fcf008a3f1488a841d221e13bc5f9849f09e25054417807f098e349c65e8df905ee392203fc82f0a3e155417883ed065e352401182dd196e380c6e68d2f021a0a5c0e6807f0f0200421f6cc891916325463e8011039a0fb43e744f188ea428c288949d0cca3e3217bc375072a088406b80eb05ee095a20ec41d0cce494423a44ef92a611d220ec4ef094a107461444ef985a127c71e447589c235bc2498485185213146b7849309c235246198493090a30a42638bd70cce493461a867f1f1a1a843538c390d1a0a4c2ab8c170496015c3df8107103a11d413a44e189c230b42498e4c89c3122c2528c2a87db211429d43cf814240a47a18102876717fc1b9439d80220dd42a94357800a11ba1a4cf3d29b204aa0cfc19f1b910c161a4830486a331c476e848f1d990cb64a2832d1d1a157474e432d8ab21ac2190c3b317e902f62f480bd22e602c218fc5bf0b7a4d0a155c1131b3909ae196831f0642208a0efc4b109ae1bb20cfd4891b55058e0b98d8c8243077c5d640b59ff22c2a057c5af0169007e00f80af03ea03762f384c2811335d46b984911add007e05781e903ea07bc00f8f4f011204849bf401f8d4e037405781e903ea07bc0cf8ce31b7209ac00f8ab902c613841ce8d7c84d7067c55a85250a46371ca698d9481fb1b446d240dd8d4e02bc0fa80dd0bce18a430080ae81bb02bc135860109de131401a80af03ea0e8415585e7098e18ac3a983ed03ea02bc06e84ef0bce18ac0f48f3d016234640b184b7098e00d41559541098a11ac3a0875307420f3c07e90ef06ae0d4483f93ed09ae2b2a07ec2f101f90f3e3a983a121ee0f3c07e92b30d4913be35380dd03ea3cf409f40dd815e07a40fa80dd0ea613ba06ec6a7015e17fc0f481f50742129c06e8035098a09ac26390f10556530c1f6c67507ea03f6643900d157e2af41a9896e81bb09ac0fa86a7027e3f1402f90b50aaa085c1d08f691baa03f41f680dc827f13c409f44f589ae25d206ed3ed201a03744b844f189e2124424e8d8e89e3367c2438d9289df45cc276c5cb220a450489344e7995e32ac2428ca889cb044c65544e19b72156c68a44ab8956138475784851db1138624584831d6912ae7648ea7083a3b0a253c5ff0d9e54e4233426b815e07d40c0c5090be5007e2ff801f22f104fe7208e51090a39a2090c1ef03ea07a405780890c0608b4218938d1e9d0226301822d07d23d3c0448121125e1b3c09f41638bc23452057c083077a0f0405781b503d20ce40c0825920de088420d959b100e3c645408394815f0ce404183c1015e1d7c7fc8082815f020c1de83c10302096405791b721d6503c197408389c2020a079cdff1bf612146fc4083895606d427283cf010607a4a9280d7044203cc283819507da09ac1ca40f39c4602a43ac408383d2020c04481f501e6567c9c281631e3a141c10c84a71ae5139619c806f04ae4b7c06b44ab895613861e3813d21d60d9e1b383388957004c1e740038956000a03ac0750005127e24f800289af1a7400144a18942000a24ec49d000501ee03d800280e701cc00144c989f2000a258c4f7000512be28280028937126c00144998932000a038c0710005129625280028953166c00144a78b26000a24ac4950005124e249800289231244001448f891e000a246c48d0005122e2458002891312240014487890e000a242c4850005120e2418002894712a40014497894e000a239c4a3000502d621b80b4833b16b40ce42c98d320b22000c2950001119e2d7861284bf10bc31e417182e2097a0d7d29d035d0996203826488c70ccc1d240af886e02ba14ec29d2b0d0b9e21b806c81c74a14071405180a20b9a05cc0b9018d0cde085833688b715f447444538cce405a228c63b018d083e10780c684e31814138444b8eae10e2224c00f2bbd10ae82e904e803f17942ff882f0a221db434a854b1f9e001400f441d892e000a201c4f10b8613b21a4d1d306910ffe20290131e990ff6832851128d90fde7168d891c65077e2d08002833b14449b99065033a077a1fac67505e1037606e8a7714e5037606e80df158d01e603c800287bb56140014387a0620f741c343f3abca30221eed0310db21b7c73d43b39c5e0734692438d876226021c4c511212217521bec5251b710d866d6800282d305a46ba435b8e363f3a19ec6db1c690cd6adf8d6c8297052c5d64331917a000a191cd771aea1b7c6b843038a2a1542180c67505ff12dc1b942eb856a1a9a09cc139160d0b7e00192bf1b35006600c8a34859301ac83e830e84d7181c001401988521d4c004833923be1d4c00c81b5018e002419c914b08523ea412c8221029e0e5426a86790bfa56443d380d71e32088c7fa8256822711cc001400984d610a400c81b51f52031c12c8221029e178c00482231ff2) (q (ReplayFast.packedGroup 6 0x199c33186650c6a12c42578757131e2e9c3a984f30136514415b82ab0e6e115e22b8483091e313222bcea50936316221cc1b30c4a04fa20ccd731ae2122c6b74291883245243008509289203347439551236a551c1f8812d0282163c0f8875300de2ec45ac8ab90522282220cc801218a036c0a291490bd244f45d88b590eae083c20c83f92022201c3ef845708722caa22bcb75145a2bf2228c5df08b110ee2fe925d0f663fda20eca67156624a459243f784620fdc5fb849917fd0fde24b83f6880f126c6ca43f79b2a126c23a4307860e2f221e7d167217a254444942ab85563b0c63384891d5d0eee2d781d8876725440f94393a17a459c3a8438b8f0200821a7c34f0716124424a8c6a871731642518ec6869f31bc77284931d950c2e0b38eb685a7354491d802d188d0aae1558ea7091e313a155c49b083909ee24a8bfa846311d45fd414b8296295a105c20b0b5e06a41de84ed03fd082e3c295cc836703640d98d95090636820d9c499033312346c741938292113a0bac113095206ca0b3c49d090a3b2a0b2c0c70876088206ac2d1036a480426a844f02ca182421a890f218a0f3c01780d500764d4413880a1046209142888199127e3ccc1034165a40206d41188609086a0b440b28373096a115c90b850b02ce24fc4ef80d882cb1c640b7817b0b8a339a072c71902de05ec68440a58d2e22d4105401d81ca029426a85e70c1210d4487906f218a00744ef918d0d521a9c7e6846b0a920b1c07b816509b2417c26e8625213653049fe927904f60e440eb4165a0de431407b8609086a243c2f3891b01420f841818017031e14a406a86250de503dea68891b0a9d007649f80e5003a03dc9b4846d027d03de26a85e7003a130cadd86090c52431406d893f01ca10d407b84b708da0ecc7ad8645016228044ae89db02260b4c6cf84a317f103de49f813f003b182426a893f218a41bc07280a50b560b1cadd80f72452189493c8ffd003a0e44186859f0132056e7258e59091230ea07bc4d50b560b1c07286090a0224fc862906f014a179c07b820308da14c42ea837f096a0d3c86583d107ed03de49f936908da0362072c4d5086a1424a9b80e5297a415c07b40a589aa029407284352a6e52f4284815b01ef280425880f682af12c450040f794020aac50440d99b3a36442438dae814b03dc30484d50bce03642ea851502b610d4487906f218a24fc70480db02ea11ac23681570a8615149b48017014a059460683bb07162b8c4df41658b2213540b295bb06ca098c1608393259a1b0c500895d110e27420bac13f13be1a9c7e684dd0776246c9c840f78c1213542f380d90baa1454289815b086a14cc29e8531121e41bc862893f1c1203dc31292791ffa00741c786512616191207bcf5d080e430206cc4d50bce10d42e984b502ea0364235871311c6154206cc4d508a2056c0ba819309661b042f384b52a1610d43048fcd0a02051406c936920de0a74472818301ee417c914862d0e0647ec2808daf092a0c2a07bc53f151203da0bac4b3096a174c0ad85e708da05d42a887130e22542c3289227118d11462e990ed0ba6412c25a815b0bce182421a906f0d2e212c2288161124e12dc9b48fcd046d114603081bc82b718242d5837302b603942cc8f1d08b90596163923302c9101e4ef92ab04050b96312896682cb1d74129840702c90b4e25786170d9221b47d283dc858f280416982c705ca13548a48177295a3fa4361895d09fe221c7c080df132d0b9617784d485a7135417784d502ee1d74a56800b13a10b1e26a8177295a1d4c8a482ef134e26e44ae800b0bc6037c27f886313a105de26a817705de02c20bbc177140106c60dd92e9084e114430192ec82ef06c40bb42538bce51ca0d8c58f01ba08220bbc113030605dc0d882530eba16e2129c4510962094a0d8c177022625440dd82c7044631843ae81b10b723332163c17702262544258818313060b1c169857f0a16332c0da42d3822612c4312830a858f05dc08984b10306094e172875d0a1505de0c184b10226094c163801905de006408984b112ba24b40bb42c792a236aa129c45104de4a5c06d81779fd25594361871f080621040d940bb8596103497f80ba803b18042f384352b123ff493c868f25c6175437e856d002a41ec28e853126a21372005c01d0bce1804316800b09721afc35e8177020a12b412941778c0222cc10686cd1135002e28d917b2b76146c2f386010c56083441981770c5a36ac00580b10376044c1638d1a80170b4c219800b0ada539c25d84b725ee13da28dc105095a0074129d5bb196905de30085e70c5a18ac7fc85b72452074c39586012a263fe485e80b102ee194400e84ad020a1394292417783a61cac39786012a263fe485e80b106d63c2c329909305f245ec27b80bb227609ec12980db203a14947be94a902ee044c1038f330a3514964d989ed0bf64dd228dccdd17f2369c6af8d4f00970d1402544f7813213da28cc4b70a89143e2b692fa858f27940ca89b2840b0b1c102450d9b424d846d5450587c64232280c4af0962256227ecd730aae35ba27cc49d17ed13de353820689e31a9c09f44ef974e037c55344c997f212145fb44759b5e12846c8441d98b6120c63340f7841a03dc45943ed89920aaa14bc3c9003d09fe21a860304fe4e2ca5c41cd8226) (ReplayFast.packedGroup 6 0x18c3e587cf1fa6211c12681231d3234dc74d86830de20dd439340739c1a387c60e8d231c42072c1b8913480c709cc13a86831d360db46a240538cd2083c0178d510096199c33286350ca60a4c031847d06d2522488a82d30aaa014c039816300a2331c66890af1941058e7068e1f183a3874691849f1c3220cc710867d06e221d2028c05118ca3a5c840849f1dc620cc76b40739c263ab40288cc880a71f2c7e9824d00e61f2c7e9824d02463a647068c411d2e331c69b849f0d560bf40298e9310663a6a091c3411b69018e334820f1aa2012c33386650526048c3e58fd300c5048e025820f0cce0a4c07bce2d1c7a37f4726848500ae21348388e5b204634ac1b58e650aee4bea039d4a71d110136107802f1cce18d4025866901ee0ae423e820f005e354433386630cca0a4c03987bf020e397c3698dfd1c9a013473040f7841e00bc33380f3855e3f14060c4ad1c7901ce14980639c7a00b4716865f1cc500be03180f3055e048c0da802f00e6012c33486670cc61994300838f0916030413f90c505c616bc7fc823b1c7103060178063024606d430094a0805f018c09180f712f6198c33386690096018c07982af024606d407b826902c612ec3a985e71e1600bc86284cd131e25f44b6896901822622134d15d12f503de35d80f682c703dc3348c810246018c91e897a8247058c0798123247a03dc134875d075d09a60b185090ebd058e079808f0096026c284801902c500be01780a100b20a3207bc6631aed03ce0798fc50cce0b92079c04b0a3503762928c7880e71d5c1c7898880c7012c33486670cc61994149810b0a16179c06e806301e603dc1348431068a522488a807319761cdc65c4073853e01cc6128737184501ce0398079021a127c6468e0b1c2a375c68f84bb0af244d41b88e16853f358c14f84bb22350d161a28d5c88633f14172cbf30a2a35ba134cd691f8a056a07bc66501e603741578d671ad2198c06e82af0e6e380a079c0dd0216142c33386350c4a03dc157847d01e503de31280f71ac62fc424f8d5c81ef18943a98fc504d1018e085850b0cce18d41b480630ea61894134810b0a16018c31280f701ba0abc6ff40638096042c03186630cce026c15786690cca09fa031c2e50c6a0da406e8063068b2fc42448d5e80c7042c28586630cce018a172c0dd0cce198c1a28d5d0216142c031c5e7014253f40318ffd05c90d1607b810b0a16199c4a440f78c6a0da4085850b0cce198c2c780f7068a1d4c13480dd0cce0abc6fc43458b1e142c2f38e3b068a016412982e4868b124c5fb40f78c6a0da402586690cce19943298293090a03dc24f858f088a0c2207bc63506d203741578dfa81bb042c285804b0cce199431a83450c4a03741b480f71cda395c2428e4681ef198c333810b0a16179c050863506d2187431286690cca13246a48059073a0d041728103086208b4a9a80f706ca0102264c63506d2042c28586250ea6199c1344445890a14846078f99187d09a61348bfd139a12246cf42698992127c2498d8e81bb0d14085850b0c4a199c31a80dd04d232a45ed849f195d09a623e84e681bb18d4025826901ba48aa09ad02306de1a0c37881348613137c22240dd8216142c1a290c52a5e037431282690096199c31a847d06260e743a083090a1e14d61b78d7c81bb042c28583450c4a0372050c0a701421372292cebb09123b421a2c6630cca568c6bb427f8a16179ca66862b00b20b9484d827f26d20d941a242e380964beca89909305c6147e0f5905d2215146e31a922a88d300b4234450f953a2e24a6b8b9289db1d5c5c444df89be313c2428c5a89bf124c24f8ea6888b3ad4764848918d90e767148e2b090a38ba1c7c04b01350d1612d80f10de50b96814883f09b90a361469028855b1a0c1ce424b8d061bc41ce404d8d0a0be4849404b841e35c402582b70cd2008c6b9404b8cce199431a804b29123f3c4198571009a424c125862509bd092e3328667009618d47e7804d212620ccaaf9488809b52242b8856b106613b428584330e9a1d7c1e583c5238e16ec2248e8a8097012c14982b7055a1114312861f0496186484985d508be544c287404b85f20a4c15b82ad088a189412586691a92199c332820d0866012c1e185af25f5012e30c861f0c6a18e432982e5211601342ea856d0e6a16dc1b5851f0a6a0d146148e471bf2012c67a4345805a0d12172c6190c3e0b947ff838f1c110d1623488151036041c3b98273049a38141a28cf08a2b12246b6424b8cd2199c33184bb02b635b412587bf020e146c28a8c328a3712246b74515982e30ac34282f90da6424c61a424b9a92402c64884891866092c5eb44458cd2352415682b70cce198c33286390ca60a4c00c850b02b6526c3af83cb078a0efc22284470b7216ec30285110a3e3a2c89883730976330c17c8d6d005a352423488151036041c3b9900b192212243428c1689db1894419820c89b315e48b344cd8a0a4cca256cbfb09123672245c45f041a424a23acbf7091e363a155cd970906368a107c2ab09e619a4333866308ba1364a55949b0156083c0a7938309621aec266420f855612c422e866309e6199ca55866929361364055820e88b31b5422c420f94ce2c94102820f05de107222ec4af0962263a22bc4570daa391424d8c3488b339142418e548557))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c18e80f50cf1024600981b52b9a471c0cf8339029e0244ae68405024a034409e8257074201dc00981b5077e0f14110825909aa035c0b2831d0cf20bec3d340d1829e095c34d832f0032004c0da86bb040a03441a34125812206bc09282b303ae4a6420495cc83af075c19740cb8866032a0ebc1af00321aec6e786bb024a00b404881af0ebe0f2c3508013036a088c03b89a90b72169410481bb1a8d06be33181d7035e434c59e41d78cc606bc94786a0835f0c9c5608410834f006471c4091ab9a02448fc832703ad024604882b9024b067c19c4091802606d43348091019e069c09286a102ce1a1c3a54125802606d406790f50ebd024604895cd21061a9a048c66900ee004c0da8c1b208a099c1058007000a032409287c70212516c0d780190ebe1aa482f8090835f109407d419f85261a9a0bed2f1050d055647e8ab482471384617848f1c9d042e6168e5b09461384a448e5c81ab399c61d8497091e067a063c0830365028ea308083806a048a03bc013018e06d2039c4a31ca1004e00984d5043e01cc8ca814f027a0064951832e80e7087c09e832f00e6053c00c92a280e7087c227833301ba4a4c2e28719085230dc89583cb0105004e00995cc806f01e4257811c802703540518073002600dc0e18cd7044201dcaf0906e81ab070c051810b042e00dc058818b002601cc685842b19ad028e01b81c31a5a083c00981d8806f00dc110810b01a900deae68217021600dc082825d194900de01b810b04de004c0aa81af0c0a042c00982170386028a01bc10b0386085c0098605006e028e039844f048a0e5406f84ff0a16337c6568373089220fa01bc5ef0386004c10b821f085244ac06e840b021609bc3028213042200dc0be85d5014613041e9828317e640bc11e82b727ce017c2c69150843f042c142420f8b4a06ec685420b85720b0401e920683b33ec40d740dd83b2452406e41d9a2924a4c87382828397346405841af9e160684205890883530954862405580f201520c9cef924e904e630084370ea6085c20d81a9032606bc20e8139145e269ca4785df05b506be4bd8fd512d1064e10b83f9086e383c4038f19032506a610b84370ea606bc0c98217086e06a420e41af9e32201c58341a987f217f469a841b28f2087c0c181a9027344a44768138835328bc5268a6f291e1cc42ef882f14d5064e540841c817302e44be416f894611cc6164163986239742528e68828f051c7fc81cb0ebe438c1f291ec828f3fe40a381a90bfe16bc311820b032605bc8fa926922f2449c018937d0ba605640d784c702c604fa0c9c20b1ff2051c31185af035207fc0ec81f9077a0f04353806d20b250d40c985af03f217fc89381f30ba6256c0ac420b8b5e17fc8da4193a16a53b20b1c6a7078600b40b841479ff2058c0a385af0b5a072c0c981f10ebe541c14141cb878257320c9c1470b5e1d7c0a385af027a064c2d681a90396082ca8282bf073641142b9820284173f1410186750585072e0a385af032616b40b181cb1f8a4df42d485c506a1072e2d785ad03520e6c2b982030cea09da0c9c05329d905c60b383170d41051e69081a9028e47d40b7c3c3003d051e0d48fc5028e0e6c1e084670ebd051e3998fcf02de0da40a3416f835209048ff905703f2082ca1a41678d4e00b47c64163a0b24df438c4135a4060b9a099c41b0dd6087a091c03b0259040e07d86a7005a10cc7c681030e9103ee7e6802d0d4d03e607d883481eb104c3d340dd80f21352031c05b00c5030e0478faa817f0b2c7c7830e81231c642e280dc80ef573403b83bf1ad6573406181b501ea34b40a7864f01f2095c00c844f01620d0c413839501c21b241ee4077ab9a030c0da8d2d01ea193c9a682c705a203e41378073218a01dc223906f00c2335c0d59185271a02fa03bc1b505a20e640398077012103e6ae6860901f24c5a048cc27012233ca07ad5cd269a031c1688d2d02f605bc919824f01e903962e285b5049e0392083c5fd0729040e343913281c716544c840a18142031c07140f78c121752071cd2d050a028669680e30142034e873806c814334b4050909707aa04d2050cd2d081e0284069905b079a04d2050c60307c608b4207903d1e1617bc7e3813301ee040c003904d014e02840918373064e433c08341038c06038c1f1822d081e3f1c09980f7121e0f9c81e81030c06243c18a84f681c71424066944901c62004743812d07c6413401888e2826b08fc6b5412397ce0f8c30185e92aa621e447183fb1e81041e032813e81ef3f7429c817081e712dc01f854528c101ce0c9814e80c7179404991870b56532202bc1f521f5014e34380518d4e00b4350404d89a25762025c04b009a3b2c2418eda809b12642438ec080973adc752848d1d55011602281670616124475240459d663b942438ec6805f0d941aa917c805b083c017866701e60134334820f005e354402586670cc6199431a8293008a3a547558ee11c3600b432f87bf020e014c23e836918c6333c840862100a1014e025820f005e198c0228e950cca3b843348d510526199c755802d0cbe1efc08380f6808b0134017804b041e19940298741008a38b46fe8e6305263934732805702690116029909305f201343a08669041e00bc6a8804b0cce199431a8653052611f4a448fcf222a0b4c2aa804500e6) (ReplayFast.packedGroup 6 0x1fe46b182431af90b0615c8d951b261fdc29a8d5c8573338c670849d19b50a9e1538ceb19de127467642a79a9a355408c8d52852b00cc6a7803119ba05c40068147054e4f446c786611abe367c14a852300561f1440c8468854f007c0b8807e853f069c0b880c3012900360d3817101860034a6190f0801b19d40d38171018600346a7829f034e05c4061800d003e360a14fc453034e05c4061800d1b42069c0b880c3006a007c9b582a3034e05c4061800d03c643c40a3805d1a1e44246af4029805255aa006c03500be0252003c007001a025214ec68b00a10a6e4b6813913110a460648f6c851f069c0288167267d0a362888fb2845701440b3931a802b078c0f781a702e2030c0188f4304560a9c00a817e84870dbc1db41a980ee090a004c1a9001104e609c8008826b04d4004428b87760022144d5730011018e0318008850b0a4400442838872002213fd4bf001102be0578008817b02f400441b18362002213bc4c30011094e12980088017002c0044275894e0022078c0f1001109ce177800884df176c004426b8c620022134c3ef0011099e47a800884cb0b3c00442638be60022130d1730011097e1dc8008828b0514004425d853a002212cc54d00110836106800884af0cdc0044255955e0022127c9cd001109269638008848f117c004424591b60022121d14d001109067038008847b51cc0044239aaca0022119c52d0011088e815800884435624004421faa8e002210cd4ff0011084e2a480088423456c004420f8eda0022104d4ad0011081694b800883a7074c00441e7a4c200220ecd1ff0011075e852800883ab451400441cda09200220dcd057001106d68348008835f40b400441a78bfe00220d0c61b0011065630c8008830316ac00441738b6200220b8c5af001105962f2800882bf180c00441578eba00220a9c5090011053e3178008827b18b4004413b8c560022092c6290011041e313800881eb189400440eb8c460022072c61f0011035e30e8008819f17a400440c98bce0022061d1b5001102de05b8e3f094230ba05bc4a309f102460ab80090a1235c203bc6010011010e0048601008501360c08008808f00242ff8509025a032409582030d66134c25f86350c6e0e1c92b804c808710cc07d403d91ba468201cc63508dd006619d800880274524004c039008600240e1801900ee004c0da80b7029e57341118257007a03941108421008e13a49b387b50f721de426d84f30746075436481cc808f178c004927b0a0d00f605b8039002606d400495cd0446095c0a78077007a08841ca8ff501d61ed43dc87a90ef2458c258831e807b02dc01c8013036a5734111803d0086095c0a7801900ee140c1d1809113e2497201ec0430012070c0bd87190b8a011c67c4039808600240e1828f00720f4407a4039807210a401e8f7e812301dc0098221007206d435a815f0bd6095c1ca95b10d9212c417a403d8072002400981b5007a059468580910d6a033c021800903860f4c01c840900ee004c0da884305e60bc416692d28123010c00c800900ee053c110925d1f1222140a48f190a56041c7fb40438072004c0da80cf00863d841f58f112b99010e2d480911ae900e601c8013036a573411180b7029e0ebc004801900ee08841ca843b01ad00e612b807704420cbc00c80b7029e3d3444287df00720fcc123824904661aec200842107fe1b947c486c50d8e050413582432b9a185408b80d6807301dc05b814f2b9a0cbc004822100860ce40a081490072096205bc03d2b9902a636c8e80801313540048013036a439c94280a900321d7c09d40a9801200f600991c70369002600484d48073006421083ff07e60c6c12182648013053cae6813d0122006400981b5065e00241e08223223e095c1f9824324220682004c13d075e00241e391e5210605c419c400980ee088406b841f003204f419780131e9a221420281b50122096418e83ff0ff6095c1628425001202a404783cb024a0b0c133803d06be07dc01c8fd90aee08e41868f6481530964197833904c2503a004c42501ae096418e80770442107c00c813d065e004c7a688851e3206d41d7809100120e5405485070592065495c80b701b60e9419c830f22aa50cca0d8239011e09f43a284bb02260d3c26388c3099634fc2d981e70a660c0a054c0090c6a109406b8259063a006409e832f00263d3444687dd11161fb420283af036a02440548173011e0f2c09282c304fa090c06182190b8a054c1a641738c0a096498983390e82118c8e6819d0b8900268a58009067105c6048817105160a2431a8327000a098c1c14171812219346ad8ed309ae39ca092c091002606d4047940a8087006402140f58ebe069a048c0910d1a0142048c6a7005a004c0da80910d421a1c31f8167011e0adc0928077037216e4104817302e203d412f417380ee16940dd8d3923f205ca092c09103ae0494353802d056e1a840b3863f0d0e1a2c0d781b9a77e54ac3af41af80ee06ec2dc81ae824b024489c8019024a05c4992950506cd05c601682b702e1049604881d700ee06e43af842f0d4e00b415b900502ce54ac09241d7802606d404786a68373060cae68077002606d411184230be2507c7d48257029e3fe411082c7072a0a6c21083052aba13ea0d7cd331a32160a092c39701eb0cac0dc40d1880a)) (q (ReplayFast.packedGroup 6 0x2025c49b09062fe2023c153019e04f2000c1530002004402586e10daa011c02980511d021a2c0248456808f004436f8153070e30c42478e51008e42f2025c00102a6012c1c3812b225a080c33a8075008e0af416180870b6d02be0a986dd1cb9011e0a98046810f054c1e18fc080eb19d40a9804b070e000403a812d02560324066886b015e43840eb8ad880eb054c0258387000216dc023c12b225a011a025c00102a6014c028868b0146051a000c15300ea021c09b804b07b6059c02886a705d60abc74a8dcd0e36023c6a88e1b1dc216dc2aa80008097054c0254137810e01d40a981370097012c85b8386826f021c03a80510d160aaa097c1531cbd021e0a98453070e01d485b817e80eb054c03a8453064501d60a9871900ea0e1c04386df1c82120c85b8e50810f1c6403a8153070e42dc06c407582a60f6c0b3805300a21a9c17582af064a1a2c04784590b6e35442aa8e2d1bfa0004731403980ee04f2008c011007230042478db0802300446d1407185e232444bd406b807651840c79084809306840519025025900e60088c0100720122010c0e5032a00fc2a084c7096e4adc2ea8639004204dc0b8851c8093368c24a8dc280733004008829f1b46124c6dd4027858e56ea010c03f026e3d040bc401180220a7460084a11b8500460088e732146365a008c69b00423134008804d18d611cc631803918ee151c5f180c9096e01247e28dcd1846009c2aa81a70602175414c857b03922fb201cc01118d611cc63180391b9a012606484b709b100e60088c6b08e6318c026869b019212dc7e28c23004e15540d383010baa0a642bd824b17d9009e05889510ab62fb2008c039030219d460a86590aea2fb42b98dcd0ad6069c2aa869b210a2f647e2802718460a6400887cb1fa60934199824b18ee41ac1ad403980d6308c11a8c6329b22f74a5e8833217a2fb46e68c7506ea0bf42718b93079e2d4a010cd970042125c11a8db08043365c251802100f201c403a84971daa00e47e28e25034e155425184971daa01f406484b70baa15e42bd8dcd1a8e0ab40e286f11a0e151c774403980d6389433d895129b242f46a384c719a63b9c64b82fd013a021a010c49709461a6c0248ed5004201acaf1806b1c4a25448b394d91a8e37342638cd300220e2c64b40218946125c0248ed5034e0c046f882a505fe3f1471284c7192e069c2aa80c9096e17542bc857b1b9a351c1ba80110f9e1f443cf847f211200846838cd3007e00e41b44049892e08d40f382790aaa06042b985750cea37346a18d5124763f140248659054a386c1ba80110f961f3c7e9879f049a42240cb83331a0a04bca9f4279846a079c0358e1b29b252f441990bd199e350c6e68edf05fa0dd44ed83cf13d1090e23d824308f1079e0b8817303ce11ec121c63506ad08d60728195096e090c2ea856b08f611e40079454843f06840ec418780a6059c1234185834e087a06cc15301b1053e767849718b9048e8c88ba68217048c08540ed82a6053a043c087030a061c3e64087846a1dbc3b287d10f1a09e40c480ec80e701cc043424382ca090a05fcfc5017d0ae603b813a80e70ae42498072857330ac2488c30853f065414f42a7a9120cc2151c29d016d0a7e07a8102852b091c106911c84ab1d5c55342239b56088c243849518a1090e0ca9106844731cc2448eb883b3053c0ccc173048200620bfcdc31b6212346d1414788ae030209cce3d0332390208cc3490365021e7348087185d030e82e9008816f02dc7208e69093e30c2046c47d027d021e24a8d9e805f37146de84a3180500ae0d3816529910056006847102e203240038511298e51f40f78222800f001c0a3800d08e205c400a83db27a208ac0b381e31afa0e7419a802b1ab10056003800d08e20462003c00d08e2069c0b8803508a64684064813b000e149c3a09150800f007c06481a703b212dc0b8813b26b600d43c3867508a6030c04681ef03f6001c00b941d010e017491680d30e8205fc3a1864d265a0c64384400782e200d40d380c90276023400f81d9096e131c3c386752342114c00680c3000e0054248874127bd00560b881ef03f603240d3935b0276069c0b880c301a600540bf802f1aaa370c64282dd162a04e454141ef834e3bec2be8290811b00d43c3867508a6051c0068471034e05c4061806f0b12078c0d18365034a0234671837d1b8d023624882e913022a545bc912316c5007e064817104ed0036006808d003e06e4237863508fa35ba0dcc1b903aa14440acc4b704a903f607e8da0803f007c0068243034e05c40618159052a051c900806f066a069655a8b951322448c5e24159834e05c414f85cb0276055c04681a7053e174c14a85cb02e2030c069815903c607bc7e282bb06ba069214fc1e3034e05c45d1429582e2069c2888fb303c62e62121c01f023305c409f401f801a00b4350868b1b1e003401686a10d16059c11181710456078c15782b7028e007c727402b86de2e5200fcd7d19ba357c6c1836f0a462e52006c01f001a05c402f84f0803f003400f817103860a7c018802b023233f467d8cff21d2127468041198aaa42846c081191b0d00ae0b8801f053e00c40fd8147006600342aa81c3052a3e842c090e9054e0ae416082430c9a00ac3e188451b72148c29d4243867e046415190030f86) (ReplayFast.packedGroup 6 0x12146b7407589fa35f2033c4f300520a7420c404b83c6000201cc039009602a473c404b8db61b8c73a40399cba398436b8e66805b0134014c02d02e605c4033802900ea014c0b39461259a3f62014c03901ea00a40254067805a00e40d0842f01f600a407a94bd018100e601681ed005205cc043809f0cea0b0c01c802d1f86074c033403982e6027c33a80870072007c0b881530162020401681ed00520afc15083631b56044c572409f810e02040148206810f00e40ca8102810352f4016c075053a1a9c0168167005205cc0408153010e012a03ac171013e03d4135809f01ea00a40b98207098a004403a80bd025b1cdc09b40bd81ea19c438a8fa3052901d603a8c06813f05b4014c1eb0051023e05e816b034e065a006c00d0526135c16a40759b9212546d5400d800201d404f800d03ee04b40b98719011e374460280f503ce36d42478da6801b05c4006409f803e01d4069800103fe07e41d08141025a056c4b6898912d2260420d88a3013d056e1d0801f02b62b645538a57174e0f0c0c8916125ad056e22088090f52056c1a982871435056e1438a66825b0e8400f83c914f62b644ba835315c9023e86f801f05c101d63ab875300ee000400f8989174e13fc152817104d602c40c38113040e3674262850c801b003407a804b03ce41cc060400d8b1e301c0068021049e056c25094891b9100360258db703ce41cc0964001800211c40068f3c800301d40148001011e0054058815f1a3205fe1418741098a45420afc001002a02c4014811982ce3462047c02904ea023c0b381c0811f00040148275039500a600081711e7a01d407a80290366059c040c17102bd00a60b88f3d000201d407a81f503e205cc2298f3109d6066479e8453016205fc33a81c31a9200a46be8741010211746d940298aba33746c18da10052369a000c04d03ea023c353800102e2054c03a8349050501d601c811900ea07340648201038e05cc0ca820d202e4bec10581c921e108360e681671e7a0932105c5c7246e47841484201841a01d20afc15f016104660e68153009a023c0fa86a70002046203ac075039b05c4006826108e2172203ac075038f01dc152407584fe05cc0c381c700ea091a0e3c18702e6071c97d90170499071e01c8187032a05cca898075849a424c80b4039819200e200fc01f00e9012e025829d07ed05b60f380c0803f05b41e0801f04bd05b60b681c701ea452c21291f104e6073410081f5013508060b6817301ea007c13581fb8e3203d410384c5002207ec09bcdc71b4e125409b41fba1be0e7c03d8136839b109402886a700a61a347b591f2838f03240eb41c19e7a0d820d4c0c9024905b60648276817b05c40d3828d08da065a044c11502e602f400a8f3d0111035e6b784911ae902f60b6817303f206a408a80bd08da05940e680d702b2065e0f7819c82b32544039411582e6059417b82b9017a05b40b981651e6e08c415a83650a6e05640e640bd82da05cc7d9854f032e0a342e78713017a0a5c0fd805b022a014c35081670c7e4b3435281c0822b02f40b68173051a3cf40b28fb30b9e0a0c09d40bd82e605b4146820103f20f2435383b280630a14058400f819212a4190804d038602f40d381250056071c0189099284a003c08a8d831e82121496440bd809a02c2050c0a102a603d405e906f12ce49e40a288510722082a078c0f1006254d4a5484bc855b145c28985b6855703d4603402b830200aa152c0c90275006e288828f00350a7e2db804c8533054c0ec427b8762290a13cca1b254a2a0a126cd6d1aea121c6b7414f85e2053a125c105046b0ca42734231809a080401a936a82bf057c6be402986e200a2113c1a70b0a42e42c3414f844e25ea046c08d016d03060a782308097012c06041e782e2079ca4483f6829f053c24784971b4108c66ce827b1b5d087e6db8dc9091a36aa0e4c00f000a11bc31c84b727c1057e2308d0a825f0abcae48312815f057c718403f807e1b8c3708e72807f02bc097403b807600fc7e341c59afa06642ae8d831b3a36841b884b1092e2fe401a809300ba0e6c18889e48333343c68a848d1a210586089807917f1006e0c080b6802f084c3888511030205940b0816d209616640d3815329920a3c0f985d5096612d400d8477002d065e0b28161124d063e288818102ca069ca6394c3012905e65ea83d2821f033c7e3803b097e11bc31c856e818f16dc03ec6a7031e0604063807d02e6026410384f517fe05e4087418f80fa05cc063809903021a9c27b84af046205e607a826a821f101c118407d818e05cc087807d09ea01e403d89be80fb05e435380f500fa12bc6d7407d821e05e406386a701ea05cc6d784b112e601f44ac410f818e1a9c0b9809917fe05e40d080c701ea05cc04c84f503022fec812848d021e53645fc4179827206620a7cbff091a2fe209cc195245104de60386dd17fd04b60a7812d091e31ca096c48d029d031e0a98179018e033409490250271047e0a98d711ade120c6b640c782a605e40b986a7023e031c096411f819a054c08f9025040503660a9813701b105e60a981810691051e0a9812b0252017cacb413982a61a9c0d9404b809611d209bc13909061264728412d82a626ea066c153043d021e0a9808308dd01d60ab809a800305cc0a9808323421e1c33a81f106ca))) (q (q (ReplayFast.packedGroup 6 0x1a9c07d83e307d601d415b82b305da49fc269833080eb01dc01580fb07d60f8c03e8053259a031c02886a7251e00641fe9489019201d409281151106020c03b80c9024a153c0519254810701dc01680f3049501d601689930032022c21b823b03760cb2015c02d00fa00640158993005e006403a402f80ee3cf41c990bd086600b400c802f131e1b244be402b80ee00b40ce802a80fb01dc03e872d02ce0064064813b1ebe11ac046407d80ee01f40b380190192459c12680ed024901f6041816700f9020e04591670eae084c6bf846b1ebd01f603b806b003203240bf813a80d701dc00c81a880af00b4071895c807b00b404e4039a46601aa00cc02d003200e44bd8f0b011610dc3ab802912ba25a401e899111fa4a2c4c087a910124a848d68975017602e201ec02d003200e44bd8f0b12d2178c014895d01161d5c0c0807d132600f435a80570e46260202bc02d0bc600a44ae858f086e031411d8985082e0634866947f15621c1421e403d805a10dc9c1925d1f1202ac4488149102226048d68f95017100e6016807701161d5c00c8029010610d435d8039132206044c980a5096203ec089824d08da48a401e8ec0807300b435d895d086e11440ee823b071a223c1338eff2b6d00660458757005a263c258896d0bfa022c20d802912ba00644bd92db007204cc40680b100ae21c4a7686c31e4500660168077131e25b42fe808b0052257421b83f90ce634d44be8985086603ec07b81810726006207bc02d005225744c888fd1e922602045c02d01162624074c07704721cbc1348423019209dc0eb847901f602a4126408b81d2022a021c23902ae007c064804281d3007c0648157047203a4021c20904a6075c2408577036202a4021808881d300b44c2801f12ba015c03b802d02ae004c4b482390e3e178c4b6841f003e25743d789810ece1b0c4c785fd0b4e28fc83c87b90f6e26440a087790eee03a40588241002e083c076c4b70a85006e03b802d00c606040dc801a81d70604015c1b90056006a074c4b1022603a42b44081810241ba072c28305bd02ee21980ba817b0fd405e40d38246280200bc01701a5036600f817681ab055ca8e4001800207e2069c1810519033e0678228819b00a40d740c3805208f2060c01f04ad01b601690e7003e01b205ec0c909b9028e0b28258813300b402f92aa811700b44c4408599ce0d2c1d4403f805a00fa041c02d131d01ae01485b680af00b44c2818912d901360678f40809300b40824047898a524201fc25b0125008e0168023029d00e60c58132805b00e4016803f010a054c85a87c702d100fe01f815307ee00e40a9910f025500e601f811e805b1a9c023803902a600fc0168283028e44b40b4404782a60fdc01fc03f008e01340a98083007a054c1914047809a00b40d380cd053d00fe0a980a3009a033401f853105220dfc0c0815300d6011c01c80d4808f013402986a702ce054c0248129010a4b340218108807f1d4c08140399afe03b404c8047007e054c01c829909d642dc06c4047810a022c016804702a6015c029833d1c5902660168185013102a625b80e5032a00a491481510ba9027e00f82c6813b259c01480f101ea06040d38029086a03ec807906f028a080c08781ad1fb9026e01a9368812f09ac00c40478ea6054c0ec8047053d02463ab8a56808f1d4c110875301223fe41d0809b034e011c27683ab0246295c5c489f5175a08bc5534071809a0934061811901610176009804d019e01dc09280d3066202f4078813f009a5724029812f0469009626384cf1f8e103c28c81e48033093401485b70a7e00943a982990162006402e95bb04aa062c038851f025901c636e8d14803300a401287530031017601485b70ea60a6405895bb04aa062c02e84c500210176262851f1a2d009604f8025049a00a42db80cd0a620dfc1914025813e087c0d080290b6e059404f813d049a02c4060851f006a52a40cc80970526150429f853107c200f401281c51afa0ac42ae930500e10096a54809300ba02c43a08025096214040c58ab2804b36746b08cdf195a320c6d98131004a027417e8378813f00a42db8139049902260d9813f032a00a42db808921a2233c7ce4089827e025c0d980f501360f141df802901ca16dc0a98239036a022415685510892426410340898dee06d2010c2930d4e008404f808900e5008604f8089033e081c0cf829300fa022405480eb01ea19d404b8021052637745f74021852601f4075867501ea02a401080f728ba026c0bc865a81ef03ac0108293011201f433a8153033e027c08b81fa81d7067c044809f0181031e03b8dd881130a4c05480890133025c04c408985261a9c06380a9052601f405e809f036619d40758035011103ae02e900c818f069c14980a9017a06a204cc04d013102f60a980988153067c04f804b005201ca04fcfc5053a0a4c04f946900be00cc044409f853a050a04bc029018d025604c818f000d021e04381628113025c0168094810f05bc61784971cb5020696690c51ffa116c05380eb01ed012e0148d730096005479e80d680cf07a4000404b805a012c00a80b08097019c2aa886507b6012c014808108a608c404482b51a9235c466b8d6b1ade1314263833f02260bc46438af8810300a46b9855510ca020471d855702ce3922040c55510ca) (ReplayFast.packedGroup 6 0x26e44e890c5246602bc43480a5035600744ed8645007200ec02e400f800a0004060800f140227a4a6b84171e1626e44e88111003a2812007c005005a01dc00080c1086e12bc03c800f0a1e03c46038bfb01ea009400c400f800a01e40608437082e0eac775880d0f2a00dc05584cf1f8e0fc4207814107a21e942c7800e805f0014254806502260fb46d580f51b3d0006002802f218a036c1fc803309fe014c0008a4d082e10fc4068795023601bc0158079134d0006002805b006613fc21b802f218a036c951805307f2015c14381410002274400e8035140a2024a03864b13c5016e002803309fe00bc86280db07f2070c02b8287006a20343ca80790235014e02d80530282015c143405b800a00b401780af030648cc058934d0066431406d89a700f2001427f811b286e1e443ca83b504f620ec4068a211fe628dcab1871f02e9014e002802f269a00cc27f83f9218a036c029804702361e4c3ca87a9101a00d41434053800a01dc01692a3015e48cc9a6842d13a200740648a05280e278c2c88f4903f9011e03c8004806b00140a092a31fe6110421f83a1006a011c0e8805313b6274435f8f49024e073a023c077000a105411692a3006a06ac08d87931e560d0c92e8f390d6a1c141d0804713a2016c0df82ab17f5011e02385911669016e57a8b0101de238201ac417006a2c2a000c077000a00cc27f802f218a036c1fc8029269a00040d194d9044a00ac07d806f00ce01fc08d88b90f2a4c349774057800a00cc27f802f218a036c95183f90f5a1ea43d887951012224408d8ff3088210fc92e806f0d6a00ac029c00500a6015c03c89d080af011c01a4053800a01e44ed404784ba3d2479381ce806b10dc11f930d0176432a019c02f218a036c5338033000a00bc1fc934d095e2e4c015841700de1dec21f4033800a4a8c59285e3086e28043918b79081a12bc03c811b286e1e4c1d083d701a500be01683f9086e00bc5338ab3083a178c20d9527089a201c40486b51e321ea493a80332746086c0588183048a00345e28de5140100ce00280ab1566036ca99810d006900be03b800507f210dc27f94d7005e286c06d952f0bc64a8c5418047082e143c89d8a7b004200cc41881930d8602ac79786b5006b00b47b98505006a0bc2023c005005a0fe4a6b8a1b25462a0c2f1802f2a5e036c21f844d10121ad43d49275015604347b9850519ee00d61548bf2805f00b4002807707f210dc27f94d7143627fc95180ab015a2a0c017806f1fca00cc53d930300f226e4014800d0032131400886b7006a143c217828b01f6056201ac02d0306178c46c8417087e4c8440487050f520a1c0a0929f1e022a540478771109202c43908632806701ec002402f800a4a8c5418437023650dc3c9879507420d0c3d48f2b101a2a541438f39087e10340a08705082e46a4287402b80ee10d4014893f01f601ca007c005005a01e46c38bf52a6a003a011c6c302ae1d9a00cc2a30661005e00280dd03b64342003c15721ad001600c8007000a01ac011851104260a3c00b88830119008e0238022800b01dc064800500320492002c077005a001c2368019098e00ac28c8fc7000a10d449f80fb00e6012c9b44005805a022c21b8005053500ae03b80190549008e15380b6800f00b40038005005625ec00c8023045600bc0f98237098a1aec008402f805a00bc003800512f61aec00891a1064e49c2017c00700560064011822b016d001e016802b0046001400c8007005e017ca158099044e0f649c3402f804600ac0178019045604fc275803508de424c06b93de805f00b40158095000e0064011808b04e211f42c4802f006a024ca54875704fa35fc3a08312805700b401180050032022c21b80c90056011c01a846f0102014c3ab8d7f006600b400c8047006a3cf44c980930032022c9448d190e824b52029c02d003200ac023803508de13ac22989932126012c02b93de808f01dc79e824d01f610d40258070805700640158047048602da023c01900e600aea4480528047006401189510056011c029c053066201dc06486670f1e446408540538c820142023c01900462544039802b8046254400c802b08b6011c0b3824c808f01dc06485d5096e0492015c077005a016c0118951000a00640458437019200ac126803508de024c09d8081006704d414d402b805a014c063804b04d9008e0168077000a00640158023000e016c04992ab006a00bca2280e7010500be00c8167027d008e00c802b000a0064039833100a219d4a338327004500ae03b80c9090201a488a857b216a53b4966802b010e175425b80b6805700b40038a4a800b01dc0168005008e00ac0458437005e53b403a847d00be4504003944b0ea2024c84c823b0066033c5ea825080eb01f400c82a3008d00be023829d005d0016023808b0eae35fc0158747216a001403a846f017e424a03ac0470d22006414e808c808f01dc016802b003201d402386a701f60e141f483e307d645f486f809d09560c24175949f24fd027603b80c90cea519c35184c50249011e03b802b010619d40648019008e0492040c02d26d2033448288b921260202041c08b0eae039203ac08b0eae00ac00c807501ca01f600c802b04c619d4023407580ee1a9c07d83db05660f8c1f582ed28ce0cc2015c077003201f401583fd2912)) (q (ReplayFast.packedGroup 6 0xe45a9400b800a1554003809f003200d43dc877900960a24003c0c9000e000400285550ea6003c15c400780021d4c0028555000e009c06480c2800f001c0e180050aaa02940008753030e093401680548013002c0008753043209248378061001a06ac00485291f8d002603080091a5a00ec050400d80160184000875320de086403680050aaa06f4a60826e8017004c00582550001002e00280630b1e002c006855500021d4c007c187012d00362aa809f031600d49bb80168017004c003400580620014000800b11de00340218ab2801b0004005801311de007c006804305ae26e450d8057003600dc3d6400d8016004c00680010ea6286c9ff8a2e801b0004477800d0962002c00f80010ea6036c0078205151a2a0c4dc82cb0196102433780ab008e0142006c4050962002c0068047003a1e4c3d48de500021d4c02181d51569003600f80431371002e00f800b001a12c400c85fd0022274400a841f00990046006801100021d4c25880290bfa006402780208053014c7d4841500bd008600f80010ea628dc4d382391ff21c7c52687f3083e290c017885d14410036008800b003e00043a98a01164a2d4c00684251f5208e47fc8a670e3e2e4c2f1801b29060d6420f81890f4e0f7c3d787ef16f20dec42e83ad15c900460058217003e00cc02e8011164a013c0098a66802301742108217006617f4988804d13a1003635d8b248017085c00582f9009200cc652400b85ae00a401082930022002c000875316a6109442e8fa90019002e01082d705260044014841f001500860158029083e0b5c010801100162b92015c6390c8e0352014c02904721ca40104029881200043a9823900463fe43948ad5167e3e2c07f401580021d4c05a4011803e00043a989d113b626fc1c080ca801b2de40688a66800b00c400087531ff20014048806d007a56ec12a8191000e002e00c85fd09620132003c4550001001600080310eae00043a9805d1ff213b42f180050d6a1b4c35d8737162a0994003920124f256ec394804706960084028837715b202ac2069378800f2e9c0008753030e017427682550082064401585fd0f7201343bc95bb080600a42388006800b2e9c0008753030e03247fc800d00520054900800b002209542628191000a07cc58a86bf0d7a14ba006c5e3174e00043a98ff909da56ec023800d04aa17f40ea8a3f00b500360008753030e01747fe92790e521a3c02280db001a2c5485f801100b200fa022c0010ea649e406484bd00ca15f4240800b29ce12e425b804480cb230493c403d807a0862031c0010ea608ca01bc795006d00165b2800480bf4ee4002405d895e0012016c02d0135016e01681a480af09e4002405582c20012029c0dd000901460c98004809f3d5c0024037806e0012026c0550009012e1ee8004808313bc002403b805a426a01cc839000900d69fc800480674f1c0024031805a02c2017c873000900ae54d8004804b4a94002402380ee1d9a00ec11b0009006e05980048033037c002400f81c20012006c8630009002e03b8106800f012c0394001800e00040058aa7003e003c4dc400b8002006c003800f001a002c5d3801f1401003652b801f134d002e002802d0bfa037c003800f0002006c00589f5003200a40068183043a1ed43dc87a91e561de493a925d015600746578443175a023c058895109c900760028077005a1ad40648029020204147b38433014e03ec00e87510d8644b41ee80bd071202c200ec077005a0324014813b0e8207bc24080b1022603f2005c02d000e003c00f801d02ae002a00dc001000a03040098007001e27d2003c023005a001401280070f0a48cc05884271a5a00bc2548a6716f207849518ae51e2a2c92003c025041234b400f801b000e007c0bd802b029a055c674401b80ee00140168063095e01e400d8c0717f602c407a84a917f900ae38c801f02f6290c5b180410bc60212012c20901b248cc02140238046000401289f5009600aa012c001086a001403b807903862e9c52b822d03060094919801b029604840be4025805a00bc0584023800a00b403b8001018234b44fa8ba7218a3c2c27f80db162a221c361906f086a4b34240807901e203ec5fd8025040d003e0028001001e3c2c0118ba709de2a9c58a88870d8600142fe84ff00f201540db81910f2253b478c93f90061008e009800f838600040078019000a01dc00e8a67143628bc06f8023110d00760028077005a03249518b251506037c0ab82390ece075c13b8cb50d1e0da4ae480510152088a00cc00514ae4a8c58a400f800a070c0008211174e13bc55384ff0bfa01e441c8b4500ee00b42198d7f1ae2329407a80fb2b9202fc0394001800a01dc00c800f00020304785801d164a00cc55990c504ce10b40578b79121e06ac1d8844b11fa14a45a980f9178900ce016841b110204440c58bc501d602c200ec0010032003c00e842f0066001403c92b109fe3c2ca6b8a83152a1aec43483b1009e2a34a1b880d01b61e54438939d006e077c37480ab14f61b0c267883505023dba019c01d00020064007803507f200ca01ac00509fe3c2c060921d081e43940ae804d14f201e405582c5023a1e443c98f190fb62a0442d8a828067001410a8155152900760008019001e10b4919802f00610066002800f0002030450094d71e16) (q (ReplayFast.packedGroup 2 0xc40f8fa510760b62004c009000e2acc0748042801300142aa8007013e002400087530bf6062c0058a67080a08e4011871f03362f1400687a71e324d9c1838b530e5619440038239000a1554000875308d6061c8b3824c801b00142aa8007013e002453385fb24ea009433c80ab164a2de4ab8805d008e) (ReplayFast.packedGroup 1 0x142aa8007013e00043a980090bf208e4011871f0d8612c40c380470952044c8b3808908ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31121 : (runProg 6 (evenMask 217) (s31121,get4 s31121 0) p31121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h80 h88 h100 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have good : Claims4 f s31121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z617 u80 80),(R (R (R Z5033 u60 60) u103 103) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7572 u24 24) u88 88),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z165,Z3866,Z165,Z165⟩,⟨Z970,Z5217,Z970,Z970⟩,⟨(R Z1817 u103 103),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),(R (R Z7684 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4442,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1170 u24 24),(R (R Z5440 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u56 Z2047 56),Z7242,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u113 Z2939 113)⟩,⟨⟨Z511,(R (R Z4835 u60 60) u124 124),Z511,Z511⟩,⟨Z1388,(R (R Z5640 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2235,(R (R Z7434 u16 16) u80 80),Z2235,Z2235⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z5085 u60 60) u124 124),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),Z6812,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2473,Z7610,Z2473,Z2473⟩⟩,⟨⟨(R u65 Z221 65),Z4050,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1003,(R Z5260 u103 103),Z1003,Z1003⟩,⟨Z1834,Z7060,Z1834,Z1834⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7734,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z386,(R (R Z4557 u100 100) u103 103),Z386,Z386⟩,⟨(R u29 Z1267 29),(R Z5482 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2150,Z7323,Z2150,Z2150⟩,Z3019⟩,⟨⟨Z544,(R Z4913 u103 103),Z544,Z544⟩,⟨Z1413,(R (R (R Z5714 u60 60) u100 100) u124 124),Z1413,Z1413⟩,⟨Z2257,(R (R Z7455 u16 16) u80 80),Z2257,Z2257⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5122,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1631 u16 16) u24 24),Z6831,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u113 Z2512 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4167,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1040 u88 88),Z5321,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u102 Z1960 102),(R (R Z7112 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7771,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z459,(R (R Z4683 u60 60) u124 124),Z459,Z459⟩,⟨Z1322,Z5535,Z1322,Z1322⟩,⟨Z2177,Z7370,Z2177,Z2177⟩,(R u127 Z3242 127)⟩,⟨⟨Z564,Z4952,Z564,Z564⟩,⟨Z1445,(R (R (R Z5780 u60 60) u100 100) u124 124),Z1445,Z1445⟩,⟨(R u45 Z2302 45),(R (R Z7473 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z931,(R Z5165 u103 103),Z931,Z931⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6857,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7663 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z310,(R (R Z4302 u60 60) u124 124),Z310,Z310⟩,⟨(R Z1118 u24 24),(R Z5391 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1981,(R (R Z7195 u16 16) u80 80),Z1981,Z1981⟩,⟨(R u56 Z2854 56),Z7809,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z495,Z4755,Z495,Z495⟩,⟨Z1355,Z5593,Z1355,Z1355⟩,⟨Z2211,(R (R Z7415 u16 16) u80 80),Z2211,Z2211⟩,Z3317⟩,⟨⟨(R Z591 u16 16),Z4986,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6752 u24 24) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2336 45),(R (R Z7503 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z695 u13 13) u16 16),(R (R Z5044 u60 60) u124 124),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),Z6793,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7577 u24 24) u88 88),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z178,Z3875,Z178,Z178⟩,⟨Z983,Z5229,Z983,Z983⟩,⟨Z1822,(R (R Z6947 u24 24) u88 88),Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z7689,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4459 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1187,Z5449,Z1187,Z1187⟩,⟨(R u102 Z2071 102),Z7275,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u62 Z2953 62)⟩,⟨⟨Z518,(R (R Z4856 u60 60) u124 124),Z518,Z518⟩,⟨Z1393,(R (R Z5660 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2239,(R (R Z7438 u16 16) u80 80),Z2239,Z2239⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z771 u77 77) u80 80),(R Z5094 u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z6819 u24 24) u88 88),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2483 u80 80),(R (R Z7633 u24 24) u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z244 u77 77),Z4078,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1018,(R Z5270 u100 100),Z1018,Z1018⟩,⟨Z1838,(R (R Z7072 u16 16) u80 80),Z1838,Z1838⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z7742,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z4579 u60 60) u100 100) u124 124),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1287 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,(R (R Z7334 u24 24) u88 88),Z2157,Z2157⟩,(R u127 Z3037 127)⟩,⟨⟨Z548,Z4922,Z548,Z548⟩,⟨Z1418,Z5732,Z1418,Z1418⟩,⟨(R Z2268 u60 60),(R (R Z7459 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z896,Z5132,Z896,Z896⟩,⟨(R (R Z1653 u80 80) u88 88),Z6841,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R (R Z7650 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4194,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1065,Z5335,Z1065,Z1065⟩,⟨(R u102 Z1964 102),Z7129,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u56 Z2797 56),Z7779,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z471,(R (R Z4700 u60 60) u124 124),Z471,Z471⟩,⟨Z1329,(R Z5545 u100 100),Z1329,Z1329⟩,⟨Z2183,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z2183,Z2183⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z569,(R Z4958 u103 103),Z569,Z569⟩,⟨Z1453,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1453,Z1453⟩,⟨(R u109 Z2313 109),(R (R Z7478 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z936,Z5173,Z936,Z936⟩,⟨(R Z1737 u38 38),Z6863,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2552 113),(R (R Z7667 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z318,(R Z4331 u100 100),Z318,Z318⟩,⟨Z1139,(R (R Z5409 u60 60) u124 124),Z1139,Z1139⟩,⟨Z1998,(R (R Z7201 u16 16) u80 80),Z1998,Z1998⟩,⟨(R u56 (R Z2864 u24 24) 56),Z7824,(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨Z499,(R (R Z4765 u60 60) u124 124),Z499,Z499⟩,⟨Z1359,(R (R Z5605 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2215,(R (R Z7422 u16 16) u80 80),Z2215,Z2215⟩,Z3321⟩,⟨⟨Z599,(R (R Z4999 u60 60) u124 124),Z599,Z599⟩,⟨(R u93 Z1489 93),(R (R Z6767 u24 24) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),(R (R Z7509 u24 24) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z720 u77 77) u80 80),Z5062,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1534 93),Z6799,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2458 u16 16),Z7587,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z188,Z3879,Z188,Z188⟩,⟨Z988,(R Z5239 u103 103),Z988,Z988⟩,⟨Z1826,(R (R Z6973 u24 24) u88 88),Z1826,Z1826⟩,⟨(R u113 Z2613 113),Z7703,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,(R (R Z4502 u60 60) u124 124),Z360,Z360⟩,⟨(R Z1196 u88 88),Z5458,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2982⟩,⟨⟨Z529,(R (R Z4886 u60 60) u124 124),Z529,Z529⟩,⟨Z1402,(R Z5682 u103 103),Z1402,Z1402⟩,⟨Z2243,(R (R Z7445 u16 16) u80 80),Z2243,Z2243⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z776 u77 77),(R Z5105 u100 100),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1593 93),(R (R Z6823 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2487 u80 80),(R (R Z7637 u24 24) u88 88),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z259,Z4099,Z259,Z259⟩,⟨Z1029,(R Z5287 u103 103),Z1029,Z1029⟩,⟨(R Z1894 u38 38),(R (R Z7076 u16 16) u80 80),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2720 113),Z7748,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,Z5515,Z1304,Z1304⟩,⟨Z2164,(R (R Z7340 u24 24) u88 88),Z2164,Z2164⟩,(R u127 Z3044 127)⟩,⟨⟨Z555,Z4926,Z555,Z555⟩,⟨Z1425,(R (R Z5740 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2281,(R (R Z7463 u16 16) u80 80),Z2281,Z2281⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z921,Z5141,Z921,Z921⟩,⟨(R (R Z1657 u80 80) u88 88),Z6847,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z290,(R Z4222 u103 103),Z290,Z290⟩,⟨(R u93 Z1082 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1968 102),Z7148,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u56 Z2841 56),Z7795,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z477,Z4737,Z477,Z477⟩,⟨Z1335,(R Z5561 u103 103),Z1335,Z1335⟩,⟨Z2187,(R (R Z7403 u16 16) u80 80),Z2187,Z2187⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z579,(R (R Z4963 u60 60) u124 124),Z579,Z579⟩,⟨(R Z1462 u124 124),(R (R Z5844 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2319 109),(R (R Z7487 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3505⟩⟩,⟨⟨⟨Z150,Z3829,Z150,Z150⟩,⟨Z955,(R (R Z5184 u60 60) u124 124),Z955,Z955⟩,⟨Z1765,Z6871,Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R (R Z7672 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,(R (R Z4360 u60 60) u124 124),Z328,Z328⟩,⟨(R Z1144 u88 88),Z5425,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2002,(R (R Z7215 u24 24) u88 88),Z2002,Z2002⟩,(R u49 Z2895 49)⟩,⟨⟨Z503,Z4785,Z503,Z503⟩,⟨Z1370,(R (R (R Z5614 u60 60) u100 100) u124 124),Z1370,Z1370⟩,⟨Z2220,(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),Z2220,Z2220⟩,Z3327⟩,⟨⟨Z606,Z5006,Z606,Z606⟩,⟨Z1500,(R (R Z6780 u16 16) u80 80),Z1500,Z1500⟩,⟨Z2382,Z7547,Z2382,Z2382⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z741,Z5068,Z741,Z741⟩,⟨(R u29 Z1555 29),Z6807,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2466,Z7605,Z2466,Z2466⟩⟩,⟨⟨(R Z192 u100 100),Z4007,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z993,Z5251,Z993,Z993⟩,⟨Z1830,(R (R Z7038 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2617 113),Z7709,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4541 u60 60) u124 124),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1200,(R Z5466 u100 100),Z1200,Z1200⟩,⟨(R u109 Z2122 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z539,Z4906,Z539,Z539⟩,⟨Z1409,(R (R Z5695 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2249,(R (R Z7450 u16 16) u80 80),Z2249,Z2249⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5115,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6827 u24 24) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2508 113),(R (R Z7642 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z275,Z4138,Z275,Z275⟩,⟨(R Z1036 u88 88),(R (R Z5300 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u102 Z1953 102),Z7102,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u62 Z2743 62),Z7758,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4662 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1311,Z5525,Z1311,Z1311⟩,⟨Z2171,Z7346,Z2171,Z2171⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨Z560,(R (R Z4934 u60 60) u124 124),Z560,Z560⟩,⟨Z1440,(R (R Z5763 u100 100) u103 103),Z1440,Z1440⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z7468 u16 16) u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z926,(R (R Z5149 u100 100) u103 103),Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6851,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7659 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z294,(R (R Z4241 u60 60) u124 124),Z294,Z294⟩,⟨Z1101,(R (R Z5370 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u102 Z1973 102),(R (R Z7191 u16 16) u80 80),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u56 Z2846 56),Z7800,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z488,(R Z4743 u103 103),Z488,Z488⟩,⟨Z1347,Z5572,Z1347,Z1347⟩,⟨Z2198,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z2198,Z2198⟩,(R u62 Z3280 62)⟩,⟨⟨(R Z586 u16 16),Z4974,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1470 29),Z6726,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z7494,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3527⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨Z962,Z5203,Z962,Z962⟩,⟨(R (R Z1812 u100 100) u103 103),Z6882,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2576 49),(R (R Z7677 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z334,(R (R Z4410 u60 60) u124 124),Z334,Z334⟩,⟨Z1148,(R Z5435 u103 103),Z1148,Z1148⟩,⟨Z2037,(R (R Z7235 u24 24) u88 88),Z2037,Z2037⟩,(R u113 Z2927 113)⟩,⟨⟨Z507,Z4802,Z507,Z507⟩,⟨Z1382,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1382,Z1382⟩,⟨Z2229,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z2229,Z2229⟩,Z3335⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5018 u60 60) u100 100) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6784 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2393 45),(R (R Z7568 u24 24) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z671,Z5037,Z671,Z671⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6789 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2412 109),(R (R Z7573 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z172,Z3868,Z172,Z172⟩,⟨Z979,(R (R Z5219 u60 60) u124 124),Z979,Z979⟩,⟨Z1819,(R (R Z6938 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u49 Z2590 49),(R (R Z7685 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4446,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1171 u24 24),Z5443,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2048,Z7245,Z2048,Z2048⟩,(R Z2942 u125 125)⟩,⟨⟨Z512,(R Z4841 u103 103),Z512,Z512⟩,⟨Z1389,(R (R Z5644 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2236,(R (R Z7435 u16 16) u80 80),Z2236,Z2236⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z750 u13 13),Z5088,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1580 93),Z6813,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2475,Z7612,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z227 65),Z4062,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1004,Z5261,Z1004,Z1004⟩,⟨Z1835,(R (R Z7069 u16 16) u80 80),Z1835,Z1835⟩,⟨(R (R Z2676 u120 120) u124 124),Z7735,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z392,(R (R Z4559 u100 100) u103 103),Z392,Z392⟩,⟨Z1278,(R Z5483 u103 103),Z1278,Z1278⟩,⟨Z2151,Z7324,Z2151,Z2151⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨Z545,Z4915,Z545,Z545⟩,⟨Z1414,(R Z5726 u103 103),Z1414,Z1414⟩,⟨Z2260,(R (R Z7456 u16 16) u80 80),Z2260,Z2260⟩,Z3434⟩⟩,⟨⟨⟨Z87,Z3726,Z87,Z87⟩,⟨Z883,(R (R Z5124 u60 60) u124 124),Z883,Z883⟩,⟨(R (R Z1632 u16 16) u24 24),Z6833,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u113 Z2513 113),(R (R Z7647 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4178 u60 60) u124 124),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1041 u88 88),Z5322,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u102 Z1961 102),(R (R Z7113 u24 24) u88 88),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2787,Z7773,Z2787,Z2787⟩⟩,⟨⟨Z460,(R (R Z4697 u60 60) u124 124),Z460,Z460⟩,⟨Z1323,Z5537,Z1323,Z1323⟩,⟨Z2179,Z7372,Z2179,Z2179⟩,(R u127 Z3244 127)⟩,⟨⟨Z565,Z4953,Z565,Z565⟩,⟨Z1447,(R Z5817 u103 103),Z1447,Z1447⟩,⟨(R u45 Z2303 45),(R (R Z7474 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z932,(R Z5166 u103 103),Z932,Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6858,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7664 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z314,Z4322,Z314,Z314⟩,⟨(R Z1119 u24 24),(R Z5392 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1987,(R (R Z7196 u16 16) u80 80),Z1987,Z1987⟩,⟨(R u56 Z2857 56),Z7813,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z496,Z4756,Z496,Z496⟩,⟨Z1356,(R (R Z5595 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2212,(R (R Z7416 u16 16) u80 80),Z2212,Z2212⟩,Z3318⟩,⟨⟨Z593,(R (R Z4988 u60 60) u124 124),Z593,Z593⟩,⟨(R u93 Z1484 93),Z6759,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7505 u24 24) u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z696 u13 13),(R (R Z5048 u60 60) u124 124),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1529 93),(R (R Z6794 u24 24) u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z7578,Z2435,Z2435⟩⟩,⟨⟨Z179,Z3876,Z179,Z179⟩,⟨Z984,Z5230,Z984,Z984⟩,⟨Z1823,(R (R Z6959 u24 24) u88 88),Z1823,Z1823⟩,⟨(R u113 Z2604 113),Z7691,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z353,Z4470,Z353,Z353⟩,⟨Z1190,(R (R Z5451 u60 60) u124 124),Z1190,Z1190⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,(R u62 Z2963 62)⟩,⟨⟨Z519,(R (R Z4860 u100 100) u103 103),Z519,Z519⟩,⟨Z1394,(R Z5665 u100 100),Z1394,Z1394⟩,⟨Z2240,(R (R Z7439 u16 16) u80 80),Z2240,Z2240⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z772 u77 77) u80 80),Z5095,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z6820 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2484 u80 80),(R (R Z7634 u24 24) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z247,(R Z4089 u103 103),Z247,Z247⟩,⟨Z1023,(R (R (R Z5274 u60 60) u100 100) u124 124),Z1023,Z1023⟩,⟨Z1840,(R (R Z7073 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u49 Z2682 49),Z7743,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R Z4580 u60 60) u100 100) u124 124),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1292 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,(R (R Z7335 u24 24) u88 88),Z2158,Z2158⟩,(R u127 Z3038 127)⟩,⟨⟨Z550,Z4923,Z550,Z550⟩,⟨Z1419,Z5733,Z1419,Z1419⟩,⟨Z2269,(R (R Z7460 u16 16) u80 80),Z2269,Z2269⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z906,Z5133,Z906,Z906⟩,⟨(R Z1654 u88 88),Z6842,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2517 113),(R (R Z7651 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z287,Z4198,Z287,Z287⟩,⟨(R u93 Z1070 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1965 102),Z7137,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z2828 127),Z7782,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z472,Z4733,Z472,Z472⟩,⟨Z1330,(R (R (R Z5548 u60 60) u100 100) u124 124),Z1330,Z1330⟩,⟨Z2184,(R (R Z7400 u16 16) u80 80),Z2184,Z2184⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z573,Z4959,Z573,Z573⟩,⟨Z1456,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1456,Z1456⟩,⟨(R u109 Z2314 109),(R (R Z7480 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z941,(R (R Z5175 u60 60) u124 124),Z941,Z941⟩,⟨(R u102 Z1755 102),Z6864,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2553 113),(R (R Z7668 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z320,(R Z4337 u103 103),Z320,Z320⟩,⟨Z1140,Z5420,Z1140,Z1140⟩,⟨Z1999,Z7205,Z1999,Z1999⟩,(R u56 (R Z2865 u24 24) 56)⟩,⟨⟨Z500,Z4773,Z500,Z500⟩,⟨Z1360,(R (R Z5609 u100 100) u103 103),Z1360,Z1360⟩,⟨Z2217,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z2217,Z2217⟩,Z3323⟩,⟨⟨Z600,(R Z5002 u100 100),Z600,Z600⟩,⟨(R u93 Z1490 93),Z6770,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7511 u24 24) u88 88),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z721 u77 77) u80 80),(R Z5063 u100 100),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R Z1552 u126 126),Z6800,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2459 u16 16),Z7589,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R Z189 u100 100),Z3881,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z989,Z5242,Z989,Z989⟩,⟨Z1827,(R (R Z6975 u24 24) u88 88),Z1827,Z1827⟩,⟨(R u113 Z2614 113),Z7705,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z366,(R (R Z4503 u60 60) u124 124),Z366,Z366⟩,⟨(R Z1197 u88 88),Z5459,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2992⟩,⟨⟨Z530,(R (R Z4891 u60 60) u124 124),Z530,Z530⟩,⟨Z1406,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1406,Z1406⟩,⟨Z2244,(R (R Z7446 u16 16) u80 80),Z2244,Z2244⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5109,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6824 u24 24) u88 88),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2505 49),(R (R Z7638 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z261,(R (R Z4110 u60 60) u124 124),Z261,Z261⟩,⟨Z1030,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1030,Z1030⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z7079 u16 16) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R Z2731 u125 125),Z7749,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z5516,Z1307,Z1307⟩,⟨Z2165,(R (R Z7341 u24 24) u88 88),Z2165,Z2165⟩,Z3045⟩,⟨⟨Z556,(R Z4929 u103 103),Z556,Z556⟩,⟨Z1427,(R (R Z5744 u60 60) u124 124),Z1427,Z1427⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z7464 u16 16) u80 80),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z922,Z5142,Z922,Z922⟩,⟨(R (R Z1658 u80 80) u88 88),Z6848,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2522,(R (R Z7655 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u102 Z291 102),(R Z4223 u103 103),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1083 93),Z5358,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1969 102),Z7153,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u56 Z2842 56),Z7797,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z478,Z4738,Z478,Z478⟩,⟨Z1337,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1337,Z1337⟩,⟨Z2188,(R (R Z7404 u16 16) u80 80),Z2188,Z2188⟩,Z3264⟩,⟨⟨Z580,(R Z4971 u103 103),Z580,Z580⟩,⟨(R Z1463 u124 124),(R (R Z5854 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2322 109),(R (R Z7489 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3506⟩⟩,⟨⟨⟨Z154,Z3830,Z154,Z154⟩,⟨Z957,Z5194,Z957,Z957⟩,⟨Z1770,Z6873,Z1770,Z1770⟩,⟨(R u113 Z2557 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z329,(R Z4390 u103 103),Z329,Z329⟩,⟨(R Z1145 u88 88),Z5426,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2030,(R (R Z7227 u24 24) u88 88),Z2030,Z2030⟩,(R u49 Z2902 49)⟩,⟨⟨Z504,(R Z4791 u103 103),Z504,Z504⟩,⟨Z1374,(R Z5625 u103 103),Z1374,Z1374⟩,⟨Z2223,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z2223,Z2223⟩,Z3328⟩,⟨⟨Z607,Z5007,Z607,Z607⟩,⟨(R u29 Z1501 29),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z7552,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z5070 u60 60) u124 124),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),Z6809,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2467,Z7607,Z2467,Z2467⟩⟩,⟨⟨(R Z193 u100 100),(R (R Z4038 u60 60) u124 124),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z997,Z5253,Z997,Z997⟩,⟨Z1831,Z7039,Z1831,Z1831⟩,⟨Z2628,Z7710,Z2628,Z2628⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4542 u60 60) u124 124),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1254,(R Z5467 u100 100),Z1254,Z1254⟩,⟨(R u109 Z2128 109),(R (R Z7306 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2996 u124 124)⟩,⟨⟨Z541,Z4907,Z541,Z541⟩,⟨Z1410,(R (R Z5699 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2251,(R (R Z7452 u16 16) u80 80),Z2251,Z2251⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5117 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1628 u24 24),(R (R Z6828 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2509 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z276,(R Z4151 u100 100),Z276,Z276⟩,⟨(R Z1037 u88 88),(R (R Z5304 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u102 Z1954 102),Z7104,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7767,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4663 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1316,Z5526,Z1316,Z1316⟩,⟨Z2174,Z7351,Z2174,Z2174⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨Z561,(R Z4942 u100 100),Z561,Z561⟩,⟨Z1441,(R (R (R (R Z5765 u60 60) u100 100) u103 103) u124 124),Z1441,Z1441⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z7469 u16 16) u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z927,(R Z5150 u100 100),Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6853,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),(R (R Z7660 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,(R (R Z4242 u60 60) u124 124),Z300,Z300⟩,⟨Z1102,(R (R Z5374 u100 100) u103 103),Z1102,Z1102⟩,⟨(R u102 Z1974 102),(R (R Z7192 u16 16) u80 80),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u56 Z2848 56),Z7803,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z489,Z4744,Z489,Z489⟩,⟨Z1348,(R (R Z5574 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2199,(R (R Z7412 u16 16) u80 80),Z2199,Z2199⟩,(R u56 Z3284 56)⟩,⟨⟨(R Z587 u16 16),(R (R Z4976 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7495,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3528⟩⟩,⟨⟨⟨Z160,Z3855,Z160,Z160⟩,⟨Z967,(R (R Z5205 u60 60) u124 124),Z967,Z967⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6886 u16 16) u80 80),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z7678 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,Z4422,Z340,Z340⟩,⟨Z1160,Z5436,Z1160,Z1160⟩,⟨(R u56 Z2038 56),Z7238,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u113 Z2928 113)⟩,⟨⟨Z508,(R (R Z4810 u60 60) u124 124),Z508,Z508⟩,⟨Z1383,Z5633,Z1383,Z1383⟩,⟨Z2230,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z2230,Z2230⟩,Z3337⟩,⟨⟨(R Z614 u80 80),(R Z5029 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z6785 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R (R Z7569 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z692 u13 13) u16 16),(R (R Z5039 u60 60) u124 124),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6790 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7575 u24 24) u88 88),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z173,Z3873,Z173,Z173⟩,⟨Z980,(R Z5227 u103 103),Z980,Z980⟩,⟨Z1820,(R (R Z6940 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u49 Z2591 49),(R (R Z7686 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4447,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1172 u24 24),Z5447,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u56 Z2049 56),Z7267,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z2946⟩,⟨⟨Z513,(R (R Z4846 u60 60) u124 124),Z513,Z513⟩,⟨Z1390,(R Z5655 u103 103),Z1390,Z1390⟩,⟨Z2237,(R (R Z7436 u16 16) u80 80),Z2237,Z2237⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z767,Z5089,Z767,Z767⟩,⟨(R u93 Z1581 93),Z6815,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2478,Z7613,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z232 65),Z4070,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1005,Z5263,Z1005,Z1005⟩,⟨Z1836,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z1836,Z1836⟩,⟨(R (R Z2678 u100 100) u124 124),Z7736,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4567 u100 100),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1281 93),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,(R (R Z7332 u24 24) u88 88),Z2152,Z2152⟩,(R Z3023 u60 60)⟩,⟨⟨Z546,Z4916,Z546,Z546⟩,⟨Z1415,(R Z5727 u103 103),Z1415,Z1415⟩,⟨(R Z2265 u60 60),(R (R Z7457 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3437⟩⟩,⟨⟨⟨Z88,Z3729,Z88,Z88⟩,⟨Z894,Z5127,Z894,Z894⟩,⟨Z1639,Z6839,Z1639,Z1639⟩,⟨(R u113 Z2514 113),(R (R Z7648 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z284,(R (R Z4179 u60 60) u124 124),Z284,Z284⟩,⟨Z1042,(R (R Z5324 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u102 Z1962 102),(R (R Z7115 u24 24) u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u56 Z2791 56),Z7776,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z465,(R (R Z4698 u60 60) u124 124),Z465,Z465⟩,⟨Z1327,(R (R Z5539 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2180,Z7375,Z2180,Z2180⟩,(R u127 Z3245 127)⟩,⟨⟨Z567,Z4955,Z567,Z567⟩,⟨Z1450,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1450,Z1450⟩,⟨(R u45 Z2306 45),(R (R Z7475 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z933,(R Z5167 u103 103),Z933,Z933⟩,⟨Z1712,Z6859,Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R (R Z7665 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z315,Z4326,Z315,Z315⟩,⟨(R Z1121 u24 24),(R (R (R Z5394 u60 60) u103 103) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1989,(R (R Z7197 u16 16) u80 80),Z1989,Z1989⟩,⟨(R u56 (R Z2862 u24 24) 56),Z7818,(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨Z497,(R Z4758 u100 100),Z497,Z497⟩,⟨Z1357,Z5602,Z1357,Z1357⟩,⟨Z2213,(R (R Z7417 u16 16) u80 80),Z2213,Z2213⟩,Z3319⟩,⟨⟨Z594,(R Z4994 u103 103),Z594,Z594⟩,⟨(R u93 Z1485 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R (R Z7506 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z718 u77 77) u80 80),Z5058,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1531 93),Z6795,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2456,Z7580,Z2456,Z2456⟩⟩,⟨⟨Z181,Z3877,Z181,Z181⟩,⟨Z985,(R (R Z5232 u60 60) u124 124),Z985,Z985⟩,⟨Z1824,Z6961,Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z7698,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z354,(R Z4481 u103 103),Z354,Z354⟩,⟨Z1193,(R Z5456 u103 103),Z1193,Z1193⟩,⟨Z2083,(R (R Z7296 u16 16) u80 80),Z2083,Z2083⟩,(R u62 Z2964 62)⟩,⟨⟨Z522,(R (R (R Z4865 u60 60) u100 100) u124 124),Z522,Z522⟩,⟨Z1395,(R (R (R Z5669 u60 60) u100 100) u124 124),Z1395,Z1395⟩,⟨Z2241,(R (R Z7443 u16 16) u80 80),Z2241,Z2241⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z773 u77 77) u80 80),Z5096,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z6821 u24 24) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2485 u80 80),(R (R Z7635 u24 24) u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z249,(R Z4091 u103 103),Z249,Z249⟩,⟨Z1024,(R Z5285 u103 103),Z1024,Z1024⟩,⟨Z1844,(R (R Z7074 u16 16) u80 80),Z1844,Z1844⟩,⟨(R u113 Z2708 113),Z7744,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4625 u103 103),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1293 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,(R (R Z7336 u24 24) u88 88),Z2159,Z2159⟩,(R u127 Z3042 127)⟩,⟨⟨Z551,Z4924,Z551,Z551⟩,⟨Z1421,(R (R Z5735 u60 60) u124 124),Z1421,Z1421⟩,⟨Z2272,(R (R Z7461 u16 16) u80 80),Z2272,Z2272⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z907,(R (R Z5135 u60 60) u124 124),Z907,Z907⟩,⟨(R Z1655 u80 80),Z6843,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),(R (R Z7652 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4206,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1076 93),(R Z5342 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1966 102),Z7138,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u127 Z2831 127),Z7784,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z475,Z4734,Z475,Z475⟩,⟨Z1332,(R Z5559 u103 103),Z1332,Z1332⟩,⟨Z2185,(R (R Z7401 u16 16) u80 80),Z2185,Z2185⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z574,Z4960,Z574,Z574⟩,⟨Z1460,Z5838,Z1460,Z1460⟩,⟨(R u109 Z2315 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3501⟩⟩,⟨⟨⟨Z139,Z3826,Z139,Z139⟩,⟨Z953,Z5178,Z953,Z953⟩,⟨(R u102 Z1756 102),Z6866,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2554 113),(R (R Z7670 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z321,(R (R Z4357 u60 60) u124 124),Z321,Z321⟩,⟨(R Z1142 u88 88),(R Z5421 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2000,Z7208,Z2000,Z2000⟩,(R u56 (R Z2866 u24 24) 56)⟩,⟨⟨Z501,(R (R Z4781 u60 60) u124 124),Z501,Z501⟩,⟨Z1368,(R Z5610 u100 100),Z1368,Z1368⟩,⟨Z2218,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z2218,Z2218⟩,Z3324⟩,⟨⟨Z601,(R Z5004 u103 103),Z601,Z601⟩,⟨(R u93 Z1493 93),Z6774,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),Z7516,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z722 u77 77),(R Z5065 u103 103),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1553,Z6801,Z1553,Z1553⟩,⟨(R Z2460 u16 16),Z7594,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R Z190 u100 100),Z3989,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z991,(R (R Z5244 u60 60) u124 124),Z991,Z991⟩,⟨Z1828,(R (R Z6980 u24 24) u88 88),Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z7707,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4521 u103 103),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1198 u88 88),(R (R Z5461 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z531,(R (R Z4895 u60 60) u124 124),Z531,Z531⟩,⟨Z1407,(R (R Z5690 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2246,(R (R Z7447 u16 16) u80 80),Z2246,Z2246⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5110,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6825 u24 24) u88 88),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2506 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z264,(R (R Z4111 u60 60) u124 124),Z264,Z264⟩,⟨Z1031,(R (R Z5295 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z7081 u16 16) u80 80),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2734,Z7751,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1309,(R (R Z5518 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2166,Z7344,Z2166,Z2166⟩,(R Z3049 u124 124)⟩,⟨⟨Z557,Z4930,Z557,Z557⟩,⟨Z1430,(R (R Z5761 u100 100) u103 103),Z1430,Z1430⟩,⟨(R Z2291 u124 124),(R (R Z7465 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z923,Z5143,Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6849,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z7656 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4224 u103 103),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1091,(R (R Z5360 u60 60) u124 124),Z1091,Z1091⟩,⟨(R u102 Z1971 102),(R (R Z7173 u16 16) u80 80),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u56 Z2843 56),Z7798,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z483,Z4740,Z483,Z483⟩,⟨Z1341,Z5566,Z1341,Z1341⟩,⟨Z2189,(R (R Z7405 u16 16) u80 80),Z2189,Z2189⟩,(R u62 (R u56 Z3278 56) 62)⟩,⟨⟨Z581,Z4972,Z581,Z581⟩,⟨(R Z1464 u124 124),(R (R Z6716 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7490,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3517⟩⟩,⟨⟨⟨Z156,Z3850,Z156,Z156⟩,⟨Z959,Z5197,Z959,Z959⟩,⟨Z1791,Z6874,Z1791,Z1791⟩,⟨(R u113 Z2558 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z331,Z4404,Z331,Z331⟩,⟨Z1146,(R (R Z5428 u60 60) u124 124),Z1146,Z1146⟩,⟨Z2035,(R (R Z7228 u24 24) u88 88),Z2035,Z2035⟩,(R u49 Z2913 49)⟩,⟨⟨Z505,(R (R Z4796 u60 60) u124 124),Z505,Z505⟩,⟨Z1380,(R Z5626 u103 103),Z1380,Z1380⟩,⟨Z2224,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z2224,Z2224⟩,Z3331⟩,⟨⟨Z611,(R (R Z5009 u60 60) u124 124),Z611,Z611⟩,⟨(R u29 Z1502 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),Z7554,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z746 u13 13) u16 16),(R Z5078 u100 100),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),Z6810,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2469,Z7608,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4039 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z998,(R (R Z5255 u60 60) u124 124),Z998,Z998⟩,⟨Z1832,Z7050,Z1832,Z1832⟩,⟨(R u56 Z2647 56),Z7716,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4543 u60 60) u124 124),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),(R (R (R Z5470 u60 60) u100 100) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,(R (R Z7320 u24 24) u88 88),Z2133,Z2133⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z542,Z4908,Z542,Z542⟩,⟨Z1411,(R (R Z5709 u100 100) u103 103),Z1411,Z1411⟩,⟨Z2253,(R (R Z7453 u16 16) u80 80),Z2253,Z2253⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5119 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1629 u16 16),Z6829,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2510 113),(R (R Z7644 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4160 u103 103),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1038 u88 88),Z5316,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 Z1956 102),(R (R Z7108 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2770 102),Z7769,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4664 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1317,Z5527,Z1317,Z1317⟩,⟨Z2175,Z7363,Z2175,Z2175⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z562,Z4947,Z562,Z562⟩,⟨Z1442,(R (R (R Z5771 u60 60) u100 100) u124 124),Z1442,Z1442⟩,⟨(R u45 Z2297 45),(R (R Z7470 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z929,(R Z5151 u100 100),Z929,Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6855,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7661 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z308,(R (R Z4243 u60 60) u124 124),Z308,Z308⟩,⟨Z1114,(R (R (R Z5379 u60 60) u100 100) u124 124),Z1114,Z1114⟩,⟨(R u102 Z1975 102),(R (R Z7193 u16 16) u80 80),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u56 Z2851 56),Z7805,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z491,(R (R Z4748 u60 60) u124 124),Z491,Z491⟩,⟨Z1353,(R (R Z5578 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2209,(R (R Z7413 u16 16) u80 80),Z2209,Z2209⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z588 u16 16),(R Z4983 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1474 29),Z6743,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z7496,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3531⟩⟩,⟨⟨⟨Z161,Z3857,Z161,Z161⟩,⟨Z968,Z5211,Z968,Z968⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6920 u24 24) u88 88),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2586 49),(R (R Z7679 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z343,Z4426,Z343,Z343⟩,⟨Z1167,Z5437,Z1167,Z1167⟩,⟨Z2039,Z7239,Z2039,Z2039⟩,(R u113 Z2933 113)⟩,⟨⟨Z509,(R (R Z4823 u60 60) u124 124),Z509,Z509⟩,⟨Z1384,(R (R Z5635 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2231,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z2231,Z2231⟩,Z3339⟩,⟨⟨Z615,(R Z5030 u103 103),Z615,Z615⟩,⟨(R u29 Z1506 29),(R (R Z6786 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2397 45),(R (R Z7570 u24 24) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z694 u13 13) u16 16),Z5042,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z6792 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),(R (R Z7576 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z175,Z3874,Z175,Z175⟩,⟨Z981,Z5228,Z981,Z981⟩,⟨Z1821,(R (R Z6941 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z7688,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4458 u60 60) u124 124),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1173 u24 24),Z5448,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u56 Z2050 56),Z7273,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u62 Z2952 62)⟩,⟨⟨Z515,(R Z4851 u103 103),Z515,Z515⟩,⟨Z1391,Z5658,Z1391,Z1391⟩,⟨Z2238,(R (R Z7437 u16 16) u80 80),Z2238,Z2238⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z768,Z5091,Z768,Z768⟩,⟨(R u93 Z1582 93),(R (R Z6818 u24 24) u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2482,Z7618,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z233 65),Z4074,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1009,(R (R Z5265 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1837,(R (R Z7071 u16 16) u80 80),Z1837,Z1837⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z7738,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z401 u80 80),(R (R (R Z4578 u60 60) u100 100) u124 124),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1286 93),Z5488,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,(R (R Z7333 u24 24) u88 88),Z2156,Z2156⟩,(R Z3025 u63 63)⟩,⟨⟨Z547,(R (R Z4918 u60 60) u124 124),Z547,Z547⟩,⟨Z1416,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1416,Z1416⟩,⟨(R Z2266 u60 60),(R (R Z7458 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z895,(R Z5130 u103 103),Z895,Z895⟩,⟨Z1645,Z6840,Z1645,Z1645⟩,⟨(R u113 Z2515 113),(R (R Z7649 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z285,(R (R Z4180 u60 60) u124 124),Z285,Z285⟩,⟨(R u29 Z1044 29),(R Z5332 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1963 102),Z7120,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u56 Z2794 56),Z7777,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z466,(R (R Z4699 u60 60) u124 124),Z466,Z466⟩,⟨Z1328,(R Z5544 u100 100),Z1328,Z1328⟩,⟨Z2182,Z7378,Z2182,Z2182⟩,(R u127 Z3246 127)⟩,⟨⟨Z568,(R Z4956 u100 100),Z568,Z568⟩,⟨Z1451,(R Z5823 u103 103),Z1451,Z1451⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7476 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z934,(R (R (R Z5169 u60 60) u103 103) u124 124),Z934,Z934⟩,⟨Z1736,Z6860,Z1736,Z1736⟩,⟨(R u113 Z2551 113),(R (R Z7666 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z317,Z4327,Z317,Z317⟩,⟨Z1128,(R (R Z5400 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1990,(R (R Z7199 u16 16) u80 80),Z1990,Z1990⟩,⟨(R u56 (R Z2863 u24 24) 56),Z7823,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z498,Z4761,Z498,Z498⟩,⟨Z1358,Z5603,Z1358,Z1358⟩,⟨Z2214,(R (R Z7420 u16 16) u80 80),Z2214,Z2214⟩,Z3320⟩,⟨⟨Z595,Z4997,Z595,Z595⟩,⟨(R u93 Z1486 93),Z6766,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7507 u24 24) u88 88),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z719 u77 77) u80 80),Z5059,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1532 93),Z6797,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2457 u16 16),Z7582,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z184,Z3878,Z184,Z184⟩,⟨Z986,Z5236,Z986,Z986⟩,⟨Z1825,(R (R Z6972 u24 24) u88 88),Z1825,Z1825⟩,⟨(R u113 Z2612 113),Z7699,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,Z4496,Z357,Z357⟩,⟨(R Z1195 u88 88),Z5457,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u62 Z2965 62)⟩,⟨⟨Z525,(R (R (R Z4880 u60 60) u103 103) u124 124),Z525,Z525⟩,⟨Z1396,(R Z5680 u103 103),Z1396,Z1396⟩,⟨Z2242,(R (R Z7444 u16 16) u80 80),Z2242,Z2242⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z774 u77 77) u80 80),(R (R Z5099 u60 60) u124 124),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6822 u24 24) u88 88),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R Z2486 u80 80),(R (R Z7636 u24 24) u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z255,Z4094,Z255,Z255⟩,⟨Z1025,(R Z5286 u103 103),Z1025,Z1025⟩,⟨Z1871,(R (R Z7075 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z7745,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,(R Z4627 u103 103),Z406,Z406⟩,⟨(R u93 Z1299 93),(R Z5511 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2161,(R (R Z7338 u24 24) u88 88),Z2161,Z2161⟩,(R u127 Z3043 127)⟩,⟨⟨Z554,Z4925,Z554,Z554⟩,⟨Z1424,Z5738,Z1424,Z1424⟩,⟨Z2275,(R (R Z7462 u16 16) u80 80),Z2275,Z2275⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z920,(R Z5140 u103 103),Z920,Z920⟩,⟨(R (R Z1656 u80 80) u88 88),Z6845,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4215 u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1077 93),Z5347,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1967 102),Z7147,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7786,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z476,Z4736,Z476,Z476⟩,⟨Z1333,(R Z5560 u103 103),Z1333,Z1333⟩,⟨Z2186,(R (R Z7402 u16 16) u80 80),Z2186,Z2186⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z575,Z4961,Z575,Z575⟩,⟨(R Z1461 u124 124),(R (R Z5840 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2318 109),(R (R Z7482 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3503⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨Z954,(R (R Z5180 u60 60) u124 124),Z954,Z954⟩,⟨(R Z1762 u100 100),Z6869,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2555 113),(R (R Z7671 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z323,(R (R Z4358 u60 60) u124 124),Z323,Z323⟩,⟨(R Z1143 u88 88),Z5424,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2001,Z7209,Z2001,Z2001⟩,Z2893⟩,⟨⟨Z502,Z4784,Z502,Z502⟩,⟨Z1369,(R Z5611 u100 100),Z1369,Z1369⟩,⟨Z2219,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z2219,Z2219⟩,Z3325⟩,⟨⟨Z605,Z5005,Z605,Z605⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z6779 u16 16) u80 80),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z7546,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z724,Z5066,Z724,Z724⟩,⟨(R u29 Z1554 29),(R (R Z6806 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2461 u16 16),Z7595,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R Z191 u100 100),Z4001,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z992,(R Z5250 u103 103),Z992,Z992⟩,⟨Z1829,Z7017,Z1829,Z1829⟩,⟨(R u113 Z2616 113),Z7708,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z376 u24 24),Z4531,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1199 u88 88),(R (R Z5465 u100 100) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z536,Z4904,Z536,Z536⟩,⟨Z1408,Z5693,Z1408,Z1408⟩,⟨Z2247,(R (R Z7448 u16 16) u80 80),Z2247,Z2247⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5112 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R (R Z6826 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4132,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1035,Z5298,Z1035,Z1035⟩,⟨(R u102 Z1951 102),(R (R Z7083 u24 24) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7754,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4661 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1310,(R Z5522 u100 100),Z1310,Z1310⟩,⟨Z2170,Z7345,Z2170,Z2170⟩,(R u62 Z3169 62)⟩,⟨⟨Z559,Z4932,Z559,Z559⟩,⟨(R Z1437 u60 60),(R (R Z5762 u100 100) u103 103),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z7467 u16 16) u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z924,(R (R Z5145 u60 60) u124 124),Z924,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6850,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z7657 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u102 Z293 102),Z4231,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1095,Z5368,Z1095,Z1095⟩,⟨(R u102 Z1972 102),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u56 Z2845 56),Z7799,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z486,(R Z4741 u100 100),Z486,Z486⟩,⟨Z1344,(R (R Z5569 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2197,(R (R Z7410 u16 16) u80 80),Z2197,Z2197⟩,(R u62 (R u56 Z3279 56) 62)⟩,⟨⟨Z585,Z4973,Z585,Z585⟩,⟨(R u29 Z1468 29),(R (R Z6719 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z7491,Z2329,Z2329⟩,Z3524⟩⟩,⟨⟨⟨Z158,Z3852,Z158,Z158⟩,⟨Z960,(R Z5200 u103 103),Z960,Z960⟩,⟨Z1811,Z6875,Z1811,Z1811⟩,⟨Z2574,(R (R Z7675 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨Z332,(R (R Z4409 u60 60) u124 124),Z332,Z332⟩,⟨(R Z1147 u88 88),Z5432,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2036 56),(R (R Z7233 u24 24) u88 88),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u113 Z2921 113)⟩,⟨⟨Z506,Z4801,Z506,Z506⟩,⟨Z1381,(R Z5627 u103 103),Z1381,Z1381⟩,⟨Z2225,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z2225,Z2225⟩,Z3333⟩,⟨⟨(R Z612 u80 80),(R (R Z5013 u100 100) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z6783 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),(R (R Z7567 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3652,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z5083,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),Z6811,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2472,Z7609,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4040 u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z999,(R Z5258 u100 100),Z999,Z999⟩,⟨Z1833,(R (R Z7056 u24 24) u88 88),Z1833,Z1833⟩,⟨(R Z2652 u60 60),Z7733,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z380,(R (R Z4544 u60 60) u124 124),Z380,Z380⟩,⟨(R u29 Z1266 29),(R Z5481 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2136,Z7322,Z2136,Z2136⟩,Z2999⟩,⟨⟨Z543,(R Z4911 u100 100),Z543,Z543⟩,⟨Z1412,(R Z5712 u100 100),Z1412,Z1412⟩,⟨Z2255,(R (R Z7454 u16 16) u80 80),Z2255,Z2255⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5121,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1630 u16 16) u24 24),Z6830,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u113 Z2511 113),(R (R Z7645 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,Z4162,Z281,Z281⟩,⟨Z1039,(R Z5319 u103 103),Z1039,Z1039⟩,⟨(R u102 Z1957 102),(R (R Z7111 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2779 102),Z7770,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4682 u60 60) u124 124),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1321,(R (R Z5529 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2176,Z7365,Z2176,Z2176⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z563,(R (R Z4949 u60 60) u124 124),Z563,Z563⟩,⟨Z1444,(R (R (R Z5776 u60 60) u100 100) u124 124),Z1444,Z1444⟩,⟨(R u45 Z2299 45),(R (R Z7471 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z930,(R (R (R Z5154 u60 60) u100 100) u124 124),Z930,Z930⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6856,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z7662 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z309,Z4296,Z309,Z309⟩,⟨(R Z1117 u24 24),(R Z5390 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u102 Z1976 102),(R (R Z7194 u16 16) u80 80),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u56 Z2852 56),Z7808,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z492,Z4753,Z492,Z492⟩,⟨Z1354,(R Z5590 u103 103),Z1354,Z1354⟩,⟨Z2210,(R (R Z7414 u16 16) u80 80),Z2210,Z2210⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨(R Z590 u16 16),Z4985,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z6749 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7501 u24 24) u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3536⟩⟩,⟨⟨⟨Z162,Z3861,Z162,Z162⟩,⟨Z969,Z5216,Z969,Z969⟩,⟨(R Z1815 u100 100),(R (R Z6933 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2587 49),(R (R Z7683 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z347,(R Z4439 u103 103),Z347,Z347⟩,⟨(R Z1169 u24 24),Z5438,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u56 Z2040 56),Z7241,(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u113 Z2934 113)⟩,⟨⟨Z510,Z4831,Z510,Z510⟩,⟨Z1385,Z5638,Z1385,Z1385⟩,⟨Z2232,(R (R (R (R Z7433 u16 16) u24 24) u80 80) u88 88),Z2232,Z2232⟩,Z3341⟩,⟨⟨(R Z616 u80 80),(R Z5031 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6787 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2409 109),(R (R Z7571 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31121 ok31121)
