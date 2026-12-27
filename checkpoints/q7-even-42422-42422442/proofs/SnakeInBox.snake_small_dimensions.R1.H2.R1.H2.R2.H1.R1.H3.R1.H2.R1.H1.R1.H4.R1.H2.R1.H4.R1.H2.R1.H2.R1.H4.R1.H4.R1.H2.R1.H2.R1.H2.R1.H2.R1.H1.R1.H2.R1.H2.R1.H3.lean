import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s37193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1958123) (lf 972874287676063782) (lf 57349)) (node (lf 118209782145159) (lf 3506547) (lf 118209782145159) (lf 118209782145159)) (node (lf 1098981675319574676) (lf 864786796167675928) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 132505178579145) (lf 1441915) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 40133315338247) (lf 7986667575) (lf 40133315338247) (lf 40133315338247)) (node (lf 1368227) (lf 105564056305694) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 1080969474155085852) (lf 12685058205) (lf 12685058205)) (node (lf 6510288969) (lf 11812274184) (lf 6510288969) (lf 6510288969))) (node (node (lf 86321394720901) (lf 3211529) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318121808009) (lf 12885590051) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503909063) (lf 8265042157312772997160) (lf 15503909063) (lf 15503909063)) (node (lf 942181) (lf 129751902421006) (lf 942181) (lf 942181))) (node (node (lf 936845489248256136) (lf 3195205) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 131403519221903) (lf 6420241635954756255760) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 8855446060660679245876) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161895) (lf 108862791794726) (lf 7584161895) (lf 7584161895)))) (node (node (node (lf 1597587) (lf 132507192107241) (lf 1062968271127281752) (lf 1597587)) (node (lf 5972893717) (lf 105562780491792) (lf 5972893717) (lf 5972893717)) (node (lf 105015642742935) (lf 105563317501976) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327403610181) (lf 16509788278) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 92919001325701) (lf 958553) (lf 92919001325701) (lf 92919001325701)) (node (lf 99517413499013) (lf 105564391890984) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 6715389548831227346974) (lf 12819226783) (lf 12819226783)) (node (lf 1007709) (lf 891809492369981448) (lf 1007709) (lf 1007709))) (node (node (lf 1171471) (lf 3490067) (lf 1171471) (lf 1171471)) (node (lf 11611234443) (lf 918844288233209928) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 8855256905078282829868) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 130851816718356) (lf 1990891) (lf 1990891))) (node (node (lf 46731190542357) (lf 3490125) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524493969) (lf 8855256889685120040976) (lf 97318524493969) (lf 97318524493969)) (node (lf 130306155323533) (lf 1008918479602712652) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110232232) (lf 16510222454) (lf 1080992019110232232) (lf 1080992019110232232)))) (node (node (node (lf 13221568645) (lf 132506789224625) (lf 1153040265016705092) (lf 13221568645)) (node (lf 1286299) (lf 105563317362712) (lf 1286299) (lf 1286299)) (node (lf 434217) (lf 6641539521041959993372) (lf 434217) (lf 434217)) (node (lf 103366625961301253300994070) (lf 1044942873944719428) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 5033287691) (lf 17249001663) (lf 5033287691) (lf 5033287691)) (node (lf 88859811120685952352403462) (lf 105564793585699) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 918839887703670814) (lf 1630403) (lf 1630403)) (node (lf 6510321741) (lf 8560262102494514708488) (lf 6510321741) (lf 6510321741))) (node (node (lf 9731956871) (lf 3473695) (lf 9731956871) (lf 9731956871)) (node (lf 97318390292645) (lf 6641512492847125954576) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035271) (lf 7527082325669036064814) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 1153035863748902932) (lf 16443580645) (lf 16443580645))) (node (node (lf 810733705035423890) (lf 3440987) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8855301943827497320616) (lf 8265105194513416765456) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16040681671) (lf 1080981565829988436) (lf 16040681671) (lf 16040681671)) (node (lf 59930162339885) (lf 118761215164496) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 4764917767) (lf 16309182643) (lf 9003056057440805912656) (lf 4764917767)) (node (lf 8117414155484147122316) (lf 105563585798172) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548443) (lf 6641611578635998052380) (lf 1548443) (lf 1548443)) (node (lf 1108004270018969750) (lf 140751448268880) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 42332338626565) (lf 17248821441) (lf 42332338626565) (lf 42332338626565)) (node (lf 2751782949) (lf 1008905279020490804) (lf 2751782949) (lf 2751782949)) (node (lf 918844288368394372) (lf 864786797241417768) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12986944728738600517712) (lf 134149814779916) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44531361882121) (lf 3440941) (lf 44531361882121) (lf 44531361882121)) (node (lf 8707709974640019669132) (lf 7895909104260166680592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 1008901980485746734) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798663) (lf 1153035863883120662) (lf 7986798663) (lf 7986798663))) (node (node (lf 84023517546404981246148614) (lf 3211625) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 7526983234382605828120) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 96766419492876) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307497500845) (lf 17181769832) (lf 130307497500845) (lf 130307497500845))))) (node (node (node (node (lf 1138821) (lf 16040911023) (lf 8560172046994641551398) (lf 1138821)) (node (lf 7896026202252887867526) (lf 3309943) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 8264925054926368129048) (lf 1499191) (lf 1499191)) (node (lf 132505178546321) (lf 13288562758) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 40134926082057) (lf 16577781975) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140078370853) (lf 900827138461597726) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548445) (lf 7896125283639350624284) (lf 1548445) (lf 1548445)) (node (lf 123709622509769) (lf 118756383326216) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 112710479126669) (lf 3358987) (lf 112710479126669) (lf 112710479126669)) (node (lf 792726454291169416) (lf 117660629778467) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535120453701) (lf 8265060171711282511912) (lf 44535120453701) (lf 44535120453701)) (node (lf 843811) (lf 1153040261392826382) (lf 843811) (lf 843811))) (node (node (lf 82814444134824463330082835) (lf 3162439) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131403384938639) (lf 774698306382430224) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 963875885588070454) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047028777) (lf 129753513033766) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 1409359877) (lf 132507192074449) (lf 1099005864239333480) (lf 1409359877)) (node (lf 119307280507017) (lf 918841536031588368) (lf 119307280507017) (lf 119307280507017)) (node (lf 1107989974220161190) (lf 900803493995544600) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 102762089264516544363790356) (lf 1044925283906158628) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 110511187435657) (lf 1007723) (lf 110511187435657) (lf 110511187435657)) (node (lf 6641602578041397330052) (lf 783720904101576748) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728433) (lf 8264916051025648255006) (lf 141300197728433) (lf 141300197728433)) (node (lf 680011) (lf 7305793433487435923464) (lf 680011) (lf 680011))) (node (node (lf 25839664226311) (lf 3277079) (lf 25839664226311) (lf 25839664226311)) (node (lf 15771984011) (lf 112163272949836) (lf 15771984011) (lf 15771984011)) (node (lf 57730333810761) (lf 963875884916981804) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990819) (lf 8560027921910960783380) (lf 1990819) (lf 1990819))) (node (node (lf 46732801187861) (lf 3244369) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849681) (lf 963875883037933584) (lf 132503030849681) (lf 132503030849681)) (node (lf 8707854109071898132676) (lf 131954281152596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288176133265261412394) (lf 118760409858116) (lf 109412288176133265261412394) (lf 109412288176133265261412394)))) (node (node (node (lf 11074183301) (lf 8892402629997261095088) (lf 8560226107782356140102) (lf 11074183301)) (node (lf 1286173) (lf 107212584943640) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 711654508668895260) (lf 516157) (lf 516157)) (node (lf 135804250415315) (lf 140750642700356) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 13624254603) (lf 140753999085758) (lf 13624254603) (lf 13624254603)) (node (lf 100616656707719) (lf 918829992434565166) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 1080969474289303582) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 81373255860236) (lf 6241755165) (lf 6241755165))) (node (node (lf 96217938911371) (lf 3227941) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739125925) (lf 684626313834856464) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 8264961095818015064110) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 1153049057888632852) (lf 15906676933) (lf 15906676933))) (node (node (lf 1237015) (lf 3408225) (lf 1237015) (lf 1237015)) (node (lf 8855301943827363070096) (lf 6198808653873847435288) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 130855844004038) (lf 738675560167014408) (lf 130855844004038) (lf 130855844004038)) (node (lf 16175177963) (lf 134154378182736) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 11208302727) (lf 7852679221) (lf 1153055659521900632) (lf 11208302727)) (node (lf 10551960982613777399830) (lf 89620667334684) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 8855220867485170778140) (lf 1466539) (lf 1466539)) (node (lf 5973401685) (lf 1098997064589541464) (lf 5973401685) (lf 5973401685))) (node (node (lf 24740957888517) (lf 3219847) (lf 24740957888517) (lf 24740957888517)) (node (lf 7046766631) (lf 105565330628662) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 864790095776350248) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 140749300662284) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1225023080250834952) (lf 3457327) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 61026049777679) (lf 864777999537651728) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 8264961099116549947444) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 91270471270436) (lf 16040927463) (lf 16040927463))) (node (node (lf 87421443301511) (lf 3178861) (lf 87421443301511) (lf 87421443301511)) (node (lf 64324987412517) (lf 6346436649659320827928) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396716465226405969936) (lf 10403037198) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856929839) (lf 134156391448686) (lf 62129856929839) (lf 62129856929839))))) (node (node (node (node (lf 1138823) (lf 62129856946281) (lf 972885283463430212) (lf 1138823)) (node (lf 13745439023113) (lf 3187075) (lf 13745439023113) (lf 13745439023113)) (node (lf 7986405415) (lf 7527082313574408159256) (lf 7986405415) (lf 7986405415)) (node (lf 5839167571) (lf 14496522328) (lf 5839167571) (lf 5839167571))) (node (node (lf 79791760605869319544422404) (lf 7986913385) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88255274414894044227608610) (lf 107212987596830) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228243487) (lf 1008892084881096732) (lf 4228243487) (lf 4228243487)) (node (lf 123159866687688) (lf 17180983304) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 112711552835717) (lf 3162383) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044931881915957384) (lf 123158188548192) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 48933703852103) (lf 8855446054063609479208) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925349) (lf 91269397528596) (lf 1925349) (lf 1925349))) (node (node (lf 12013723795) (lf 3293511) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651726) (lf 6715425569931664982032) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 8265060179407863906358) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789388489) (lf 13154779204) (lf 132506789388489) (lf 132506789388489)))) (node (node (node (lf 2483134469) (lf 141303419347177) (lf 8560181070686570725444) (lf 2483134469)) (node (lf 118757524684948) (lf 1080971122617221136) (lf 118757524684948) (lf 118757524684948)) (node (lf 9076653868811560468630) (lf 8855355973274968883224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 118759067967576) (lf 1761367) (lf 1761367))) (node (node (lf 7379382255801213173892) (lf 17248919741) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526040113556504708) (lf 900814488306475052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151792) (lf 864790095105261598) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1810635) (lf 1153029265873731592) (lf 1810635) (lf 1810635))) (node (node (lf 9961376916589078724614) (lf 3391773) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 59926403964965) (lf 117660831105108) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485877828) (lf 7896125292435443646508) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258181) (lf 936845489449074708) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516071190675) (lf 3473749) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766673) (lf 900799095949033488) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854107422429315212) (lf 8855355999663247949896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 135253084520516) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1006706695) (lf 1990771) (lf 1153049061244076102) (lf 1006706695)) (node (lf 10478164998020038606860) (lf 878294296783290396) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516139) (lf 7895963154052764991516) (lf 516139) (lf 516139)) (node (lf 135804250415255) (lf 1044943975603830854) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 1155085) (lf 2105585) (lf 1155085) (lf 1155085)) (node (lf 127005875364007) (lf 1008901984982138926) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 7896125284738862252062) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1810637) (lf 91268860657676) (lf 1810637) (lf 1810637))) (node (node (lf 10671480967) (lf 3162407) (lf 10671480967) (lf 10671480967)) (node (lf 103915728511117) (lf 5829873768000938803216) (lf 103915728511117) (lf 103915728511117)) (node (lf 119310502109321) (lf 105564793897006) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 114359276273686) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832447000599) (lf 3514795) (lf 47832447000599) (lf 47832447000599)) (node (lf 7717969971) (lf 7379400274593406222360) (lf 7717969971) (lf 7717969971)) (node (lf 130855441318030) (lf 891787501265010696) (lf 130855441318030) (lf 130855441318030)) (node (lf 130307900154029) (lf 129756868477016) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 13355835527) (lf 16443662517) (lf 1153056760912593012) (lf 13355835527)) (node (lf 87421510402190) (lf 1008892084880957468) (lf 87421510402190) (lf 87421510402190)) (node (lf 4094074925) (lf 864791194482688028) (lf 4094074925) (lf 4094074925)) (node (lf 53332287348761) (lf 140753058881640) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 81000833945388945089052676) (lf 3326211) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727112224777) (lf 109964048269347) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736542807803314182) (lf 7379517376979811090472) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 141302345474257) (lf 1153049057351761932) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 114910844559503) (lf 3359035) (lf 114910844559503) (lf 114910844559503)) (node (lf 11142328850567594852366) (lf 7895918111459421437968) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772262603) (lf 105565196550196) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 114360215797796) (lf 16577847527) (lf 16577847527))) (node (node (lf 118207768879239) (lf 3162479) (lf 118207768879239) (lf 118207768879239)) (node (lf 64324987297813) (lf 756688305919426584) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432081) (lf 140747421474836) (lf 14027432081) (lf 14027432081)) (node (lf 1648378493627318318) (lf 17181868148) (lf 1648378493627318318) (lf 1648378493627318318))))) (node (node (node (node (lf 1204363) (lf 1657386792662171752) (lf 972891880533196880) (lf 1204363)) (node (lf 48929945346057) (lf 702640711203520528) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104730988573316399126) (lf 7527091320773662916632) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839151123) (lf 15972810779) (lf 5839151123) (lf 5839151123))) (node (node (lf 92918464454791) (lf 974953) (lf 92918464454791) (lf 92918464454791)) (node (lf 99517413531813) (lf 1080971123556745246) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581247) (lf 864783498035396638) (lf 1581247) (lf 1581247)) (node (lf 123159866572952) (lf 792724803009429512) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 7527046280383705464964) (lf 3408145) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020251147) (lf 131954281570416) (lf 3020251147) (lf 3020251147)) (node (lf 48933166964745) (lf 864790096044785708) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 114359142055956) (lf 1925351) (lf 1925351))) (node (node (lf 29139004465171) (lf 3375437) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783085) (lf 8264952072126085890064) (lf 106114751783085) (lf 106114751783085)) (node (lf 112713566560397) (lf 1008916280579457096) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461640) (lf 15570698344) (lf 1080992019110461640) (lf 1080992019110461640)))) (node (node (node (lf 4630814725) (lf 141303419347121) (lf 9002947964452679057476) (lf 4630814725)) (node (lf 237595) (lf 878297595049787416) (lf 237595) (lf 237595)) (node (lf 3691323417) (lf 8855401009271242670104) (lf 3691323417) (lf 3691323417)) (node (lf 65426915254295) (lf 972885277557686299) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 7379454317793767399556) (lf 140753864720572) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 56628540203047) (lf 1008900880973979692) (lf 56628540203047) (lf 56628540203047)) (node (lf 581699) (lf 864791194616905758) (lf 581699) (lf 581699)) (node (lf 1663131) (lf 1153030365385375752) (lf 1663131) (lf 1663131))) (node (node (lf 96216999387275) (lf 3522845) (lf 96216999387275) (lf 96216999387275)) (node (lf 11068532865973856059428) (lf 1008923975214694486) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502125765) (lf 8265105209906579554348) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564549) (lf 8560172037099036901396) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516071190661) (lf 3424599) (lf 99516071190661) (lf 99516071190661)) (node (lf 132504104607913) (lf 7896125277042280857616) (lf 132504104607913) (lf 132504104607913)) (node (lf 14027415695) (lf 8265105227498765598796) (lf 14027415695) (lf 14027415695)) (node (lf 59930564993069) (lf 127556637229126) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 1543626759) (lf 16443662547) (lf 8781623070961850581072) (lf 1543626759)) (node (lf 846763051944411276) (lf 810733699330375708) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 94905178124558540946620442) (lf 864785696924467228) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804116066455) (lf 1107994368239648838) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 24740957888523) (lf 17248952513) (lf 24740957888523) (lf 24740957888523)) (node (lf 8486285992611741450374) (lf 105565197197364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713432342661) (lf 8855401012569777553438) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510338079) (lf 118756651761676) (lf 6510338079) (lf 6510338079))) (node (node (lf 1187857) (lf 3309863) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 6715317483540607893520) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 918829987132964910) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 17181098006) (lf 7047274567) (lf 7047274567))) (node (node (lf 47832447049751) (lf 3309923) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388627) (lf 8264843990133075312664) (lf 12282388627) (lf 12282388627)) (node (lf 44535388905489) (lf 1107970729612066824) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175177901) (lf 17181638744) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 7305658333200028598407) (lf 7986896983) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 303139) (lf 878294296917508126) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 918839887569453084) (lf 12953559213) (lf 12953559213)) (node (lf 6510288981) (lf 81372987424776) (lf 6510288981) (lf 6510288981))) (node (node (lf 112709673787531) (lf 3514795) (lf 112709673787531) (lf 112709673787531)) (node (lf 128104447402149) (lf 112163071557667) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503794375) (lf 105564391243816) (lf 15503794375) (lf 15503794375)) (node (lf 140752589652184) (lf 108861181181966) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 114910844559497) (lf 3522875) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015240155303) (lf 864783497095872528) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 900818887158333492) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 135250937036836) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782145171) (lf 3408241) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702859460773) (lf 864785696656031768) (lf 134702859460773) (lf 134702859460773)) (node (lf 16175079633) (lf 11006861348) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 972874287541846052) (lf 16175194343) (lf 16175194343)))))) (node (node (node (node (node (lf 548871) (lf 16040943791) (lf 1044931881714122790) (lf 548871)) (node (lf 6715326495144419672198) (lf 3539315) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098977826827436180) (lf 7379481339386699038744) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912724066449) (lf 13154607172) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 13745036271621) (lf 13798700558169410289718) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400995) (lf 105563720015902) (lf 1400995) (lf 1400995)) (node (lf 1548469) (lf 900805693018800156) (lf 1548469) (lf 1548469)) (node (lf 53332287234073) (lf 107761266884616) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 95117487743109) (lf 3227913) (lf 95117487743109) (lf 95117487743109)) (node (lf 128104984289445) (lf 12886237268) (lf 128104984289445) (lf 128104984289445)) (node (lf 14430036103) (lf 8855337967672552390696) (lf 14430036103) (lf 14430036103)) (node (lf 827459) (lf 130851414065166) (lf 827459) (lf 827459))) (node (node (lf 936845489248239752) (lf 3227973) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 96218744414351) (lf 6641602564839673528336) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 900825490804768822) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584161893) (lf 114360350015526) (lf 7584161893) (lf 7584161893)))) (node (node (node (lf 7158066364012550996100) (lf 132507192107217) (lf 1071975470382039128) (lf 7158066364012550996100)) (node (lf 5972893705) (lf 107215269789712) (lf 5972893705) (lf 5972893705)) (node (lf 135802505322663) (lf 963875883574804504) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972254741) (lf 2097307) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 110511187370117) (lf 860249) (lf 110511187370117) (lf 110511187370117)) (node (lf 125906229502117) (lf 900812295390167080) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564847) (lf 864785697058684958) (lf 1564847) (lf 1564847)) (node (lf 778323) (lf 936845488643768328) (lf 778323) (lf 778323))) (node (node (lf 17043571204107) (lf 3277077) (lf 17043571204107) (lf 17043571204107)) (node (lf 15772000427) (lf 963880284506996808) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 900825490133680172) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925315) (lf 134150351650836) (lf 1925315) (lf 1925315))) (node (node (lf 46732801155093) (lf 3539277) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849705) (lf 900825488254631952) (lf 132503030849705) (lf 132503030849705)) (node (lf 130306960629957) (lf 1080976073640771660) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080992018976014504) (lf 2097328) (lf 1080992018976014504) (lf 1080992018976014504)))) (node (node (node (lf 10000375941) (lf 141303419117745) (lf 9003056050843736145988) (lf 10000375941)) (node (lf 1302683) (lf 107215269855256) (lf 1302683) (lf 1302683)) (node (lf 434201) (lf 6715326497336932417564) (lf 434201) (lf 434201)) (node (lf 103367511432038939215151126) (lf 1098986069473263684) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 80396297311661228071944203) (lf 17248936127) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 100617059377319) (lf 105564794544174) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 105563720155166) (lf 1663171) (lf 1663171)) (node (lf 6510321693) (lf 1153040260990173192) (lf 6510321693) (lf 6510321693))) (node (node (lf 96217938927759) (lf 3522847) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318390292621) (lf 864774701002719248) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 810743596075876398) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 8560262109091584475156) (lf 15638241477) (lf 15638241477))) (node (node (lf 810731505810817156) (lf 3539291) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8855234388183685070992) (lf 8855401004873196158992) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 13624729743) (lf 8855446079352376918102) (lf 13624729743) (lf 13624729743)) (node (lf 13429734148749317144620) (lf 127557308317776) (lf 13429734148749317144620) (lf 13429734148749317144620)))) (node (node (node (lf 4765048839) (lf 1108019665060905138) (lf 1153049061915164752) (lf 4765048839)) (node (lf 1302559) (lf 107215269888028) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 864786796436111388) (lf 1564851) (lf 1564851)) (node (lf 1108003719927611542) (lf 1044953871208480856) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 24740957921293) (lf 3162371) (lf 24740957921293) (lf 24740957921293)) (node (lf 22542605918217) (lf 1080962877555081268) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 7895990182247599030312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 135249326424076) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1224988445433233416) (lf 3457325) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8707709976289488437388) (lf 6346391609265000529936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262138234951729288) (lf 8855401021365870575662) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986798631) (lf 9076770944255903072278) (lf 7986798631) (lf 7986798631))) (node (node (lf 87421443301523) (lf 3309929) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187621) (lf 711652309645639704) (lf 3557187621) (lf 3557187621)) (node (lf 53331750363153) (lf 882790748511567884) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906480301) (lf 130857722298476) (lf 15906480301) (lf 15906480301))))) (node (node (node (node (lf 1204357) (lf 16040911023) (lf 1153040263003439142) (lf 1204357)) (node (lf 7896026205551489900678) (lf 3342711) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691405351) (lf 6715425574329711493144) (lf 3691405351) (lf 3691405351)) (node (lf 132506252353681) (lf 13959913552) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 79790579942186610048679940) (lf 16577781943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 29140078338053) (lf 918821190502998046) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564735) (lf 8265060165114212745244) (lf 1564735) (lf 1564735)) (node (lf 123709622509721) (lf 127552476479496) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 112711552868493) (lf 3195149) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044931881915957412) (lf 117660630409302) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 48933166964805) (lf 1008898681950863400) (lf 48933166964805) (lf 48933166964805)) (node (lf 942187) (lf 82473304375316) (lf 942187) (lf 942187))) (node (node (lf 10134659219) (lf 3211591) (lf 10134659219) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 7895981161854204739600) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 1008911881861857334) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807456308923179341512744) (lf 130853024677926) (lf 108807456308923179341512744) (lf 108807456308923179341512744)))) (node (node (node (lf 2483101701) (lf 132507192074417) (lf 1108013063494090856) (lf 2483101701)) (node (lf 119307280490633) (lf 79170474893328) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107989974220161174) (lf 8855337958876459368472) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 102762974726248130400632852) (lf 1044926383417786406) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 110512261177481) (lf 17248985325) (lf 110512261177481) (lf 110512261177481)) (node (lf 8412526040113757855906) (lf 105564659351587) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115624304816) (lf 8855211861385427648542) (lf 106115624304816) (lf 106115624304816)) (node (lf 1007691) (lf 7674728314962298044424) (lf 1007691) (lf 1007691))) (node (node (lf 25840603766799) (lf 3293463) (lf 25840603766799) (lf 25840603766799)) (node (lf 8633859947400709554314) (lf 1008918473160097859) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 1008911881190768684) (lf 48933703852041) (lf 48933703852041)) (node (lf 8929278100447367282850) (lf 8560036929110215540756) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 46732801122309) (lf 3375445) (lf 46732801122309) (lf 46732801122309)) (node (lf 106114751766697) (lf 1008911879311720464) (lf 106114751766697) (lf 106114751766697)) (node (lf 8117504253868195217548) (lf 1008923977160851542) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 127556503011396) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 13221666949) (lf 9445818464107209818288) (lf 1153035867104346182) (lf 13221666949)) (node (lf 10478020865789331144716) (lf 963877532842246168) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499763) (lf 7895918118056491204636) (lf 499763) (lf 499763)) (node (lf 119311441748119) (lf 936857582399258694) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 11476787339) (lf 17181884606) (lf 11476787339) (lf 11476787339)) (node (lf 127005875314855) (lf 918841538044854318) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042086981) (lf 900806792530427934) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305037) (lf 8559955859918876213260) (lf 15101305037) (lf 15101305037))) (node (node (lf 10671480971) (lf 3260709) (lf 10671480971) (lf 10671480971)) (node (lf 130303739125901) (lf 7895891089861657165840) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013061) (lf 8855256906177794457646) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 90170020102166) (lf 15906676901) (lf 15906676901))) (node (node (lf 17044108140563) (lf 3440993) (lf 17044108140563) (lf 17044108140563)) (node (lf 1466419) (lf 6641530511643681980440) (lf 1466419) (lf 1466419)) (node (lf 114362766901390) (lf 747682759421771784) (lf 114362766901390) (lf 114362766901390)) (node (lf 132507057873069) (lf 135253889826896) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 13355786375) (lf 64329148440629) (lf 1153056759033544792) (lf 13355786375)) (node (lf 10551960982613777399822) (lf 85767544659996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 864790094971043868) (lf 1466523) (lf 1466523)) (node (lf 48934106603545) (lf 1108004263844298840) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 42333143932933) (lf 3227907) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727112241161) (lf 918834390481076278) (lf 57727112241161) (lf 57727112241161)) (node (lf 56630687899719) (lf 8264952085320225423400) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585320401323098192) (lf 1153035863212032012) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 79724190736521) (lf 3359031) (lf 79724190736521) (lf 79724190736521)) (node (lf 11142112669538808283150) (lf 7379409277394614468624) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7181279307) (lf 8855256909476329340980) (lf 7181279307) (lf 7181279307)) (node (lf 16577798375) (lf 11812503588) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985504407) (lf 3195245) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074917) (lf 864783497632743448) (lf 4094074917) (lf 4094074917)) (node (lf 14027432137) (lf 1044920335231418382) (lf 14027432137) (lf 14027432137)) (node (lf 62129856897071) (lf 135255903092846) (lf 62129856897071) (lf 62129856897071))))) (node (node (node (node (lf 1204359) (lf 62129856946257) (lf 1044942877501489220) (lf 1204359)) (node (lf 1677910037) (lf 3219847) (lf 1677910037) (lf 1677910037)) (node (lf 7986405399) (lf 7896017195049270280216) (lf 7986405399) (lf 7986405399)) (node (lf 7718215763) (lf 15570526312) (lf 7718215763) (lf 7718215763))) (node (node (lf 79791760605869320014209030) (lf 7986913369) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88255274378863047984037892) (lf 963877533244899358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 1080949679992766492) (lf 12953575607) (lf 12953575607)) (node (lf 123159866687640) (lf 6125057697579801018376) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 112711552966797) (lf 3211535) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044931881915941000) (lf 123158187999299) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729796874311) (lf 6641611587432091074604) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990885) (lf 11812372500) (lf 1990885) (lf 1990885))) (node (node (lf 14161207443) (lf 3342663) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715618958) (lf 864790094165737488) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 918844288031883336) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789388457) (lf 13288996934) (lf 132506789388457) (lf 132506789388457)))) (node (node (node (lf 4630618117) (lf 132507057856721) (lf 1153030369411907652) (lf 4630618117)) (node (lf 972861642219094152) (lf 734172511369134104) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3691421737) (lf 963853888913047576) (lf 3691421737) (lf 3691421737)) (node (lf 48934106587207) (lf 891820488761327684) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 7379454313395251101828) (lf 16443613373) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1368103) (lf 918828892922937388) (lf 1368103) (lf 1368103)) (node (lf 140750441922736) (lf 7527082316872943042590) (lf 140750441922736) (lf 140750441922736)) (node (lf 1810587) (lf 7674737322161552801800) (lf 1810587) (lf 1810587))) (node (node (lf 9961448974183116652550) (lf 3440925) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538124849165) (lf 123151745450051) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485877768) (lf 8265060173910305767468) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 972874286468104212) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516339626131) (lf 3539285) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 8265042144118633463824) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898083468) (lf 1080973869248577608) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986469458493610) (lf 17181474884) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 1543577607) (lf 7986913395) (lf 1153056757825585222) (lf 1543577607)) (node (lf 85837127663780156267462668) (lf 774708756574732316) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1007679) (lf 8264898035527627112476) (lf 1007679) (lf 1007679)) (node (lf 135804116164807) (lf 1044943973456347206) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 15944059559947) (lf 2105569) (lf 15944059559947) (lf 15944059559947)) (node (lf 127005875298439) (lf 1008901980485607470) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 8855355976573503766558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832738461) (lf 11812306956) (lf 14832738461) (lf 14832738461))) (node (node (lf 11745222791) (lf 3211559) (lf 11745222791) (lf 11745222791)) (node (lf 130304007577741) (lf 6346382602065745772560) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595131529) (lf 963875885051199534) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 118757322850326) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 30238650327059) (lf 3539297) (lf 30238650327059) (lf 30238650327059)) (node (lf 12282405043) (lf 7526974227183351070744) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 972862740790706184) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 130856380121176) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 11208417415) (lf 16443547829) (lf 11208417415) (lf 11208417415)) (node (lf 104464276209814) (lf 1080949679992627228) (lf 104464276209814) (lf 104464276209814)) (node (lf 4094074909) (lf 8264961085922410414108) (lf 4094074909) (lf 4094074909)) (node (lf 5973401673) (lf 140753863925876) (lf 5973401673) (lf 5973401673))) (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7046766601) (lf 109964049014856) (lf 7046766601) (lf 7046766601)) (node (lf 98531217821732469624815622) (lf 8264961092519480180776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345441489) (lf 82472901722126) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 97316510998665) (lf 3391803) (lf 97316510998665) (lf 97316510998665)) (node (lf 11142328850567594819598) (lf 8264852992934283558928) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980235) (lf 963875885453852724) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 118758262374436) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782161559) (lf 3211631) (lf 118209782161559) (lf 118209782161559)) (node (lf 99517816152213) (lf 8264898033328603856920) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206729) (lf 10403102742) (lf 15101206729) (lf 15101206729)) (node (lf 16175194347) (lf 17181884534) (lf 16175194347) (lf 16175194347))))) (node (node (node (node (lf 1335435) (lf 1657386792662171728) (lf 1044949474571255888) (lf 1335435)) (node (lf 5972893719) (lf 878294295977984016) (lf 5972893719) (lf 5972893719)) (node (lf 100617327796375) (lf 819738700702728216) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309215443) (lf 15972917358) (lf 16309215443) (lf 16309215443))) (node (node (lf 110510650499207) (lf 974937) (lf 110510650499207) (lf 110510650499207)) (node (lf 125905692598437) (lf 774711505823563816) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292335) (lf 7895963155152276619294) (lf 12819292335) (lf 12819292335)) (node (lf 778333) (lf 7969741112153366380552) (lf 778333) (lf 778333))) (node (node (lf 7527046286980976582794) (lf 3457297) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7181017131) (lf 131954281152579) (lf 7181017131) (lf 7181017131)) (node (lf 57729259986953) (lf 8264952087519248678956) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 118757188632596) (lf 1990887) (lf 1990887))) (node (node (lf 46731190509587) (lf 3391821) (lf 46731190509587) (lf 46731190509587)) (node (lf 97318524526737) (lf 864791193677381648) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510062301381) (lf 1080973874617516104) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080992019110461608) (lf 15839133804) (lf 1080992019110461608) (lf 1080992019110461608)))) (node (node (node (lf 9463472261) (lf 132507057660081) (lf 1153035866970128452) (lf 9463472261)) (node (lf 253979) (lf 810737553325326360) (lf 253979) (lf 253979)) (node (lf 450601) (lf 8855446045267516456984) (lf 450601) (lf 450601)) (node (lf 65426781003847) (lf 972885282054144068) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 1138699) (lf 140753327849660) (lf 1138699) (lf 1138699)) (node (lf 88858040197222780681601030) (lf 1008913530458210348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 7527091324072197799966) (lf 614467) (lf 614467)) (node (lf 120960373571738) (lf 7969930263337716285448) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 9731956875) (lf 3359007) (lf 9731956875) (lf 9731956875)) (node (lf 11068532857727317475340) (lf 1008923970718318659) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147973) (lf 8855446056262632734764) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564517) (lf 8560181044298291658772) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516339626117) (lf 3539287) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030800529) (lf 8855355968876922372112) (lf 132503030800529) (lf 132503030800529)) (node (lf 16040730823) (lf 8855401037858544992332) (lf 16040730823) (lf 16040730823)) (node (lf 62129722662989) (lf 130855172161606) (lf 62129722662989) (lf 62129722662989)))) (node (node (node (lf 2617368583) (lf 16443662515) (lf 9002983999846767853648) (lf 2617368583)) (node (lf 990878240020267148) (lf 819744752848519196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564861) (lf 774704903452196892) (lf 1564861) (lf 1564861)) (node (lf 1108004270019068102) (lf 140750776918086) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 42333143932939) (lf 17248821441) (lf 42333143932939) (lf 42333143932939)) (node (lf 8486322021408760414342) (lf 105565196410932) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907571875973) (lf 864785697729773608) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376054815) (lf 127552744914956) (lf 6376054815) (lf 6376054815))) (node (node (lf 9346855575561) (lf 3326247) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709976289488486564) (lf 864776900026007568) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906121) (lf 8265060175009817395246) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 792724803948953622) (lf 7047274535) (lf 7047274535))) (node (node (lf 47832446984199) (lf 3342691) (lf 47832446984199) (lf 47832446984199)) (node (lf 16308953267) (lf 8855139800492854706200) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192781) (lf 140747891343368) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057627309) (lf 130857453863016) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 1122313) (lf 7986896951) (lf 1122313) (lf 1122313)) (node (lf 319523) (lf 783715955963707422) (lf 319523) (lf 319523)) (node (lf 12953559197) (lf 105563585937436) (lf 12953559197) (lf 12953559197)) (node (lf 53332287332377) (lf 82472499068936) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 95118293049483) (lf 3547567) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318121824393) (lf 112163072270412) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512007) (lf 963875884648546344) (lf 13490512007) (lf 13490512007)) (node (lf 140752589652176) (lf 114358739402766) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 792713258540826760) (lf 3350935) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524477583) (lf 7379454313390888255504) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551710789) (lf 7896125296833490157620) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 17181212708) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985488007) (lf 3457393) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702322458773) (lf 8264916047727113371672) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206673) (lf 11141341222) (lf 15101206673) (lf 15101206673)) (node (lf 1974511) (lf 1044931881579905060) (lf 1974511) (lf 1974511)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16040943791) (lf 1107982276497424422) (lf 77978150488493595035746308)) (node (lf 7895918115861830975622) (lf 3252619) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 783709903683698712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556881) (lf 13154345028) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 22541666230281) (lf 16577880279) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466531) (lf 107215269904414) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 8265042150715703230492) (lf 12684992669) (lf 12684992669)) (node (lf 6510288921) (lf 108860778528776) (lf 6510288921) (lf 6510288921))) (node (node (lf 112709673787525) (lf 3293449) (lf 112709673787525) (lf 112709673787525)) (node (lf 128104447385737) (lf 12885590083) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486466154191170060422) (lf 918826688598081576) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827427) (lf 135249460641806) (lf 827427) (lf 827427))) (node (node (lf 1204243) (lf 3293509) (lf 1204243) (lf 1204243)) (node (lf 131403384971431) (lf 6715389541134645952528) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 918839889314283574) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584161865) (lf 118758396592166) (lf 7584161865) (lf 7584161865)))) (node (node (node (lf 1089541) (lf 132507192107185) (lf 1108004267401068632) (lf 1089541)) (node (lf 84122774184073) (lf 900827137522073616) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968320663) (lf 1008911879848591384) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135043605) (lf 2097275) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 110512261111941) (lf 1693418338862825560) (lf 110512261111941) (lf 110512261111941)) (node (lf 125905692565637) (lf 918826693899681832) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564831) (lf 7527046288075924013086) (lf 1564831) (lf 1564831)) (node (lf 778315) (lf 972874285662797832) (lf 778315) (lf 778315))) (node (node (lf 25839664226315) (lf 3162391) (lf 25839664226315) (lf 25839664226315)) (node (lf 11745452171) (lf 1080973874818842696) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 918839888643194924) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925283) (lf 135249863294996) (lf 1925283) (lf 1925283))) (node (node (lf 29139004465157) (lf 3178833) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751783057) (lf 918839886764146704) (lf 106114751783057) (lf 106114751783057)) (node (lf 121509793800333) (lf 117660629778516) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 108864805060676) (lf 1925227) (lf 1925227)))) (node (node (node (lf 11074117765) (lf 9445818464107210014928) (lf 1153049061109858372) (lf 11074117765)) (node (lf 1269907) (lf 89620398899224) (lf 1269907) (lf 1269907)) (node (lf 335897) (lf 864778000342958108) (lf 335897) (lf 335897)) (node (lf 103367511432038939215052822) (lf 1107993268728021060) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 9597722763) (lf 16577847487) (lf 9597722763) (lf 9597722763)) (node (lf 96218610196615) (lf 105564793757742) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728707) (lf 963875883977457694) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 1153049057083326472) (lf 6241820749) (lf 6241820749))) (node (node (lf 10671497359) (lf 3178789) (lf 10671497359) (lf 10671497359)) (node (lf 130304007577771) (lf 7379382255796850196496) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906183) (lf 8855247898978539700270) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241445) (lf 1153040261795479572) (lf 15638241445) (lf 15638241445))) (node (node (lf 810733704834072708) (lf 3318163) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8855301943827497320592) (lf 8855446040869469945872) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040681615) (lf 1269883) (lf 16040681615) (lf 16040681615)) (node (lf 110016382146554406048989228) (lf 129756331606096) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 9597689991) (lf 2007157) (lf 9003056061838852423768) (lf 9597689991)) (node (lf 10551816850382935736334) (lf 918823944650850332) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564843) (lf 7527055294175667142684) (lf 1564843) (lf 1564843)) (node (lf 1777753) (lf 1044953869060997208) (lf 1777753) (lf 1777753))) (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 57727112241189) (lf 105565330522147) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026930679425286276) (lf 8264925063722461151272) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1585320401457348696) (lf 17181016076) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1225023080250851340) (lf 3506477) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1433647) (lf 6641539514444890226704) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769480) (lf 8855446057362144362542) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6912794663) (lf 1153040261929697302) (lf 6912794663) (lf 6912794663))) (node (node (lf 100615582834835) (lf 3342697) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187605) (lf 7895918115857467949080) (lf 3557187605) (lf 3557187605)) (node (lf 62127843385361) (lf 936833944040112140) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855504637150434525356) (lf 135255768875116) (lf 8855504637150434525356) (lf 8855504637150434525356))))) (node (node (node (node (lf 1335429) (lf 1958063) (lf 891820490170613828) (lf 1335429)) (node (lf 7896026205551422750854) (lf 3424633) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309031) (lf 864790094702608408) (lf 4228309031) (lf 4228309031)) (node (lf 8855446076609772716176) (lf 14496235547) (lf 8855446076609772716176) (lf 8855446076609772716176))) (node (node (lf 79791760533807327459983364) (lf 16577650871) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528894341157) (lf 918841536971112478) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309039) (lf 8855355975473992138780) (lf 4228309039) (lf 4228309039)) (node (lf 119311441666201) (lf 130851011411976) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 95118293049477) (lf 3244301) (lf 95118293049477) (lf 95118293049477)) (node (lf 8560081976655523119240) (lf 117660629778499) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259987013) (lf 8265105207707556298792) (lf 57729259987013) (lf 57729259987013)) (node (lf 106994141370981130044981282) (lf 8559964871516177481748) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12013707411) (lf 3227975) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 6641611572038928285712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 1080969475899916342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404873) (lf 135251071254566) (lf 132506789404873) (lf 132506789404873)))) (node (node (node (lf 4630585349) (lf 141303419363537) (lf 7674737355146901635140) (lf 4630585349)) (node (lf 84122707067016) (lf 963877532305375248) (lf 84122707067016) (lf 84122707067016)) (node (lf 1107986125593821334) (lf 918817892505059352) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 102762974708232082422267924) (lf 1071947981182058534) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 110512261243017) (lf 17248985309) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412490009117514285188) (lf 105564660326444) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151792) (lf 6641611579735509680158) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 104576584825608356753915930) (lf 7969876220142187741192) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 25840603750411) (lf 3326231) (lf 25840603750411) (lf 25840603750411)) (node (lf 1417261) (lf 1080976073842098252) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 1080969475228827692) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 882802293920530452) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840614172431630340) (lf 3391829) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318390276241) (lf 1080969473349779472) (lf 97318390276241) (lf 97318390276241)) (node (lf 8707800064226900869260) (lf 1080981571198910550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 129755526299716) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 13221798021) (lf 9445818464106941382832) (lf 8560262136579375169606) (lf 13221798021)) (node (lf 10478164980977407000588) (lf 1008889885857701912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499755) (lf 8855148809891132719132) (lf 499755) (lf 499755)) (node (lf 135804250415303) (lf 972886381565771846) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 13624270987) (lf 17181819070) (lf 13624270987) (lf 13624270987)) (node (lf 127004935774343) (lf 963877534318641198) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734412128261) (lf 8855337962174994251806) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843421) (lf 1153002877862707212) (lf 1843421) (lf 1843421))) (node (node (lf 11745222795) (lf 3309861) (lf 11745222795) (lf 11745222795)) (node (lf 97318390243469) (lf 8264825971336519286800) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035269) (lf 900825490267897902) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 11812388886) (lf 16443547845) (lf 16443547845))) (node (node (lf 30238650343447) (lf 3473761) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691421747) (lf 6715317487938654404632) (lf 3691421747) (lf 3691421747)) (node (lf 130855844003982) (lf 96766150270984) (lf 130855844003982) (lf 130855844003982)) (node (lf 15906726093) (lf 17181573200) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 10134610055) (lf 7852564533) (lf 1153055660595642472) (lf 10134610055)) (node (lf 86441664369572064459407374) (lf 963856087936163868) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1400987) (lf 7379508363183486566428) (lf 1400987) (lf 1400987)) (node (lf 53332287348809) (lf 140751984877656) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 42334217674757) (lf 3260675) (lf 42334217674757) (lf 42334217674757)) (node (lf 2751766537) (lf 1008906383028650038) (lf 2751766537) (lf 2751766537)) (node (lf 12027736550504451858498) (lf 8855247895680004816936) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 123709890961617) (lf 1153040261258608652) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 97316511015053) (lf 3178809) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142328850567594852390) (lf 7526983229984559317008) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5167996939) (lf 900825490670551092) (lf 5167996939) (lf 5167996939)) (node (lf 15638257863) (lf 107763145932836) (lf 15638257863) (lf 15638257863))) (node (node (lf 118208171548823) (lf 3244397) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557072917) (lf 7379454317788934766616) (lf 3557072917) (lf 3557072917)) (node (lf 15101206733) (lf 10403086356) (lf 15101206733) (lf 15101206733)) (node (lf 1648379043718709350) (lf 17181818990) (lf 1648379043718709350) (lf 1648379043718709350))))) (node (node (node (node (lf 1335431) (lf 62129856913489) (lf 1044943977013116998) (lf 1335431)) (node (lf 48929945346069) (lf 3416479) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633258007) (lf 8855247886883911794712) (lf 65424633258007) (lf 65424633258007)) (node (lf 5704933395) (lf 15838961772) (lf 5704933395) (lf 5704933395))) (node (node (lf 79791760605869320014209028) (lf 974965) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 88255274414891845003001860) (lf 1008893184392585246) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 8855401011470265925660) (lf 12953575599) (lf 12953575599)) (node (lf 119311374549144) (lf 7969732104954111623176) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 6346382602072256233604) (lf 3244303) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 123158390112352) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 864786797509853228) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876163) (lf 107762072190996) (lf 1876163) (lf 1876163))) (node (node (lf 7748434236364146507923) (lf 3424585) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 7379508356586416799760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 109964048367688) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108474212521) (lf 13960085584) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 2483200005) (lf 132507057856689) (lf 7969930296323065118788) (lf 2483200005)) (node (lf 118757524684936) (lf 702645109250031640) (lf 118757524684936) (lf 118757524684936)) (node (lf 3691421721) (lf 1080947480969510936) (lf 3691421721) (lf 3691421721)) (node (lf 65426915254343) (lf 891820486613844036) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 7379454317793297612932) (lf 140753864851676) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 30239724216359) (lf 94563637682220) (lf 30239724216359) (lf 30239724216359)) (node (lf 140750441906352) (lf 7896017198347805163550) (lf 140750441906352) (lf 140750441906352)) (node (lf 1728715) (lf 7969885227341442498568) (lf 1728715) (lf 1728715))) (node (node (lf 9961448981879698046982) (lf 3473693) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59926403915789) (lf 123158389325908) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485861384) (lf 963864884029325356) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693637) (lf 1044931880506163220) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321931657349) (lf 3359063) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030833297) (lf 8855337954478412857360) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027415751) (lf 8855446071655795523656) (lf 14027415751) (lf 14027415751)) (node (lf 1941613) (lf 114362497499206) (lf 1941613) (lf 1941613)))) (node (node (node (lf 2617319431) (lf 111830139851395719213236274) (lf 8560262142076933308496) (lf 2617319431)) (node (lf 103914386137229) (lf 783715955829489692) (lf 103914386137229) (lf 103914386137229)) (node (lf 417835) (lf 6420241642551826022428) (lf 417835) (lf 417835)) (node (lf 118211661586583) (lf 1071965571220619334) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 24740152582155) (lf 2105537) (lf 24740152582155) (lf 24740152582155)) (node (lf 6715398561535624495238) (lf 1080971124630487086) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115941660810297348) (lf 963857187447930910) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1810589) (lf 107761535320076) (lf 1810589) (lf 1810589))) (node (node (lf 11745353871) (lf 3227943) (lf 11745353871) (lf 11745353871)) (node (lf 130304812884133) (lf 6420169578360718196752) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668971721) (lf 1008911881324986414) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 134150485868566) (lf 1892455) (lf 1892455))) (node (node (lf 47830836371475) (lf 3162467) (lf 47830836371475) (lf 47830836371475)) (node (lf 12148170899) (lf 702645110390882328) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 1044920334828765192) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823917) (lf 134154915053656) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 13355901063) (lf 134706416615604) (lf 13355901063) (lf 13355901063)) (node (lf 104464276209806) (lf 1080971123422527516) (lf 104464276209806) (lf 104464276209806)) (node (lf 4094009373) (lf 8855256896282189807644) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 76974940848136) (lf 5973401625) (lf 5973401625))) (node (node (lf 86321394720907) (lf 3449251) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318121824421) (lf 109964048269379) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736550504384708614) (lf 900825489865244712) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1153045214430691536) (lf 91268994875406) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 114908697043081) (lf 3473723) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318524510375) (lf 8855148803294062952464) (lf 97318524510375) (lf 97318524510375)) (node (lf 1925323) (lf 1008911881727639604) (lf 1925323) (lf 1925323)) (node (lf 16040911015) (lf 127554355527716) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985488019) (lf 3285391) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702322573477) (lf 8855193843688383250456) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948553) (lf 10067337238) (lf 16174948553) (lf 16174948553)) (node (lf 16175194347) (lf 7969741127546529169444) (lf 16175194347) (lf 16175194347))))) (node (node (node (node (lf 1597579) (lf 1657386792662138960) (lf 140751448440912) (lf 1597579)) (node (lf 1677893641) (lf 105562780229648) (lf 1677893641) (lf 1677893641)) (node (lf 135801968418983) (lf 900825488791502872) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430134419) (lf 16509747227) (lf 14430134419) (lf 14430134419))) (node (node (lf 92919001325703) (lf 7852597337) (lf 92919001325703) (lf 92919001325703)) (node (lf 99517145063557) (lf 783718705078321192) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 8264898036627138740254) (lf 12819292319) (lf 12819292319)) (node (lf 761939) (lf 8560036922513145774088) (lf 761939) (lf 761939))) (node (node (lf 7527046286980775231620) (lf 3522833) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7181033515) (lf 131954483134576) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852101) (lf 864791195556429868) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892547) (lf 127553281785876) (lf 1892547) (lf 1892547))) (node (node (lf 46732801122323) (lf 3440973) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 7527091316375616405520) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306155323589) (lf 112163071623244) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 15973351534) (lf 8855486620552901755048) (lf 8855486620552901755048)))) (node (node (node (lf 10000343173) (lf 141303419314385) (lf 8560262135479863541828) (lf 10000343173)) (node (lf 221203) (lf 105563317100568) (lf 221203) (lf 221203)) (node (lf 450585) (lf 6198817663272125448220) (lf 450585) (lf 450585)) (node (lf 65426780905495) (lf 972885279906660420) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 1006739467) (lf 134156258083004) (lf 1006739467) (lf 1006739467)) (node (lf 88859811084653856798556166) (lf 1080958479508570156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 8264961087021922041886) (lf 680003) (lf 680003)) (node (lf 1810525) (lf 8560226073697495678984) (lf 1810525) (lf 1810525))) (node (node (lf 87420906365063) (lf 3408159) (lf 87420906365063) (lf 87420906365063)) (node (lf 11068532865973856059404) (lf 1080987063388209219) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 110514274869385) (lf 6715425586424339398702) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 1153030366190682132) (lf 6778560549) (lf 6778560549))) (node (node (lf 6641530511650192507012) (lf 3359067) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607889) (lf 1008885487811330064) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027382927) (lf 8855446073854818779212) (lf 14027382927) (lf 14027382927)) (node (lf 62129722662957) (lf 135253218738246) (lf 62129722662957) (lf 62129722662957)))) (node (node (node (lf 4764852231) (lf 16577880275) (lf 9076770976141740277840) (lf 4764852231)) (node (lf 990895282651873428) (lf 105563585536028) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548467) (lf 7895981168451274506268) (lf 1548467) (lf 1548467)) (node (lf 972895731106496662) (lf 972891874627551259) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 42334217674763) (lf 17248952545) (lf 42334217674763) (lf 42334217674763)) (node (lf 8486322024707295297670) (lf 98966985932852) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311429) (lf 8264916056523206393896) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843297) (lf 129751768203276) (lf 1843297) (lf 1843297))) (node (node (lf 44531361898509) (lf 3375405) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707655931444491223180) (lf 7379400270195359711248) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769540) (lf 8855355985369596788782) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927751) (lf 1107982275423682582) (lf 7449927751) (lf 7449927751))) (node (node (lf 84022336846697872777953286) (lf 3424615) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16308920467) (lf 6641539518842936737816) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395921) (lf 10403020812) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676941) (lf 134155988795496) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 13745036271623) (lf 7986798679) (lf 13745036271623) (lf 13745036271623)) (node (lf 352291) (lf 878297595452440606) (lf 352291) (lf 352291)) (node (lf 1581245) (lf 963875883843239964) (lf 1581245) (lf 1581245)) (node (lf 5973385289) (lf 90169080578056) (lf 5973385289) (lf 5973385289))) (node (node (lf 112710479093899) (lf 3383707) (lf 112710479093899) (lf 112710479093899)) (node (lf 128104984289447) (lf 112163071557699) (lf 128104984289447) (lf 128104984289447)) (node (lf 127008023060679) (lf 1008911880922333224) (lf 127008023060679) (lf 127008023060679)) (node (lf 140752589619408) (lf 118756785979406) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 936828446616682632) (lf 3547567) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 131403519221927) (lf 7895963147455695224848) (lf 131403519221927) (lf 131403519221927)) (node (lf 42336231399437) (lf 8855355988668131672116) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 11812519974) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118208171532423) (lf 3482023) (lf 118208171532423) (lf 118208171532423)) (node (lf 846776247694688404) (lf 8855211858086892765208) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16174948497) (lf 1441819) (lf 16174948497) (lf 16174948497)) (node (lf 16175194287) (lf 140749300858916) (lf 16175194287) (lf 16175194287)))))) (node (node (node (node (node (lf 1106053) (lf 1958119) (lf 140749300875302) (lf 1106053)) (node (lf 7896026205551489900690) (lf 3277175) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1098981675319459988) (lf 7895990173451506008088) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 132505178579089) (lf 13288824902) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 40133852274697) (lf 16577880247) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351717) (lf 900806791725080606) (lf 1351717) (lf 1351717)) (node (lf 1548461) (lf 918820091528314908) (lf 1548461) (lf 1548461)) (node (lf 5973286937) (lf 114358336749576) (lf 5973286937) (lf 5973286937))) (node (node (lf 95118293082253) (lf 3326217) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104984289417) (lf 13087801428) (lf 128104984289417) (lf 128104984289417)) (node (lf 1646665) (lf 7896125290236420390952) (lf 1646665) (lf 1646665)) (node (lf 843843) (lf 17181032462) (lf 843843) (lf 843843))) (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (node (lf 131403384971407) (lf 864785696119160848) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 105565330767926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584161833) (lf 127554489745446) (lf 7584161833) (lf 7584161833)))) (node (node (node (lf 872488965) (lf 141303419363561) (lf 140751985311832) (lf 872488965)) (node (lf 119307280507029) (lf 918813493921603600) (lf 119307280507029) (lf 119307280507029)) (node (lf 855784546461073558) (lf 1080969473886650392) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974726248130400632900) (lf 747687708499165220) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 92919001391241) (lf 1007731) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229436549) (lf 1080956280485314600) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744817) (lf 774706002963824670) (lf 141300197744817) (lf 141300197744817)) (node (lf 1007711) (lf 1044931879700856840) (lf 1007711) (lf 1007711))) (node (node (lf 17043571204103) (lf 3211543) (lf 17043571204103) (lf 17043571204103)) (node (lf 15772016811) (lf 112155823800387) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 105564659679276) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 17181081620) (lf 1990851) (lf 1990851))) (node (node (lf 46731190509573) (lf 3211601) (lf 46731190509573) (lf 46731190509573)) (node (lf 132504104607919) (lf 105562780631056) (lf 132504104607919) (lf 132504104607919)) (node (lf 130305886822541) (lf 123158187999316) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 114362363281476) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 13221601413) (lf 9445818464107210014896) (lf 7969930297422576746566) (lf 13221601413)) (node (lf 1269899) (lf 83568521404440) (lf 1269899) (lf 1269899)) (node (lf 1405152774043533336) (lf 7526983236581629083676) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 119311441748167) (lf 140750642249755) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 11476770955) (lf 17181884654) (lf 11476770955) (lf 11476770955)) (node (lf 127005338443943) (lf 107215270035502) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 1008911880251244574) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 78074720927756) (lf 6241820701) (lf 6241820701))) (node (node (lf 11745239183) (lf 3195173) (lf 11745239183) (lf 11745239183)) (node (lf 95119232770189) (lf 7526956208386795044880) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125705) (lf 864791195690647598) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443613413) (lf 9003056024455457079316) (lf 16443613413) (lf 16443613413))) (node (node (lf 810733705035423876) (lf 3375457) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8855301943827497287824) (lf 5829873772398985314328) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16040648847) (lf 10402988040) (lf 16040648847) (lf 16040648847)) (node (lf 13429720636300764741676) (lf 130855843250256) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 10134560903) (lf 7852679253) (lf 1153049062452035672) (lf 10134560903)) (node (lf 10551960965571011592206) (lf 918841536836894748) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 7895990175650529263644) (lf 1564827) (lf 1564827)) (node (lf 53332287348821) (lf 1071975466825269336) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 42334217707533) (lf 3195139) (lf 42334217707533) (lf 42334217707533)) (node (lf 2751782921) (lf 105565331415094) (lf 2751782921) (lf 2751782921)) (node (lf 1026932878448541828) (lf 8855220874082240544808) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1585320401457348688) (lf 972874285931233292) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1225023080250851336) (lf 3359023) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 34637770711055) (lf 6715326490739862650896) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443753096) (lf 864791196093300788) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108203214782563847118569510) (lf 1153049058022850582) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 118207768879251) (lf 3359083) (lf 118207768879251) (lf 118207768879251)) (node (lf 29140480991253) (lf 8855148807692109463576) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192721) (lf 1044920335097200652) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 17181802604) (lf 1957999) (lf 1957999))))) (node (node (node (node (lf 1597573) (lf 1974385) (lf 936856486444400708) (lf 1597573)) (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 3691307031) (lf 7379508360984463310872) (lf 3691307031) (lf 3691307031)) (node (lf 1728595) (lf 14496784472) (lf 1728595) (lf 1728595))) (node (node (lf 79791760605864921497911300) (lf 1112522164304265398) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88253503491431971867082756) (lf 86867056287774) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309023) (lf 963856087936303132) (lf 4228309023) (lf 4228309023)) (node (lf 123709622395033) (lf 135249057988616) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 112710479093893) (lf 3293453) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044928033423917192) (lf 123158187999267) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 40136939708425) (lf 8855401018067335692328) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 90169885884436) (lf 1892581) (lf 1892581))) (node (node (lf 14161191059) (lf 3260743) (lf 14161191059) (lf 14161191059)) (node (lf 8781442908838841073806) (lf 864786795630805008) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939107644646129676) (lf 8265042165009354391606) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108608430249) (lf 17181229094) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 1409392645) (lf 141303419363505) (lf 7969885260326791331908) (lf 1409392645)) (node (lf 972861642219094152) (lf 1008885487811190800) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107989974220062870) (lf 8265060162915189489688) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 102762974726248130400518164) (lf 118759067680795) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 6198790635083801870468) (lf 17248919773) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526037914533249156) (lf 107215270019116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140750441922748) (lf 864786796570329118) (lf 140750441922748) (lf 140750441922748)) (node (lf 1810643) (lf 8560172030501967134728) (lf 1810643) (lf 1810643))) (node (node (lf 25840603750407) (lf 3375389) (lf 25840603750407) (lf 25840603750407)) (node (lf 24741897609229) (lf 117653516222531) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 900814489111822380) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 891809493175287828) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321931657363) (lf 3424597) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030833321) (lf 7527172381168909221904) (lf 132503030833321) (lf 132503030833321)) (node (lf 8707854109071898132620) (lf 1080987068757049440) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 130855037943876) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1105927) (lf 9445818463007429755056) (lf 1153040265150922822) (lf 1105927)) (node (lf 10478164998020038606868) (lf 711654507528044572) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1007677) (lf 864783497901178908) (lf 1007677) (lf 1007677)) (node (lf 119311441649815) (lf 972886379418288198) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 7453250302387237781643) (lf 16510730430) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617059360903) (lf 1008901980485435427) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943860034904130) (lf 918821191039942686) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101304989) (lf 90169349013516) (lf 15101304989) (lf 15101304989))) (node (node (lf 96217938911367) (lf 3326245) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304007577765) (lf 8855121781696298680336) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906181) (lf 918839888777412654) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 108861718052886) (lf 16443547813) (lf 16443547813))) (node (node (lf 47830836387863) (lf 3490145) (lf 47830836387863) (lf 47830836387863)) (node (lf 7717953587) (lf 864776900562878488) (lf 7717953587) (lf 7717953587)) (node (lf 130855843971214) (lf 96766151057416) (lf 130855843971214) (lf 130855843971214)) (node (lf 15906726061) (lf 127557845188696) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 11208351879) (lf 7852433461) (lf 1153056760107286632) (lf 11208351879)) (node (lf 855771350710796430) (lf 1008895937198424092) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 855787295240175770) (lf 7896017197248293535772) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510288983) (lf 1071984265065775208) (lf 6510288983) (lf 6510288983))) (node (node (lf 42334217805837) (lf 3293443) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046766629) (lf 1008906378532118582) (lf 7046766629) (lf 7046766629)) (node (lf 12027664485213765386246) (lf 864791195287994408) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 141302345474265) (lf 8707908114877520871436) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 97316511015049) (lf 3211577) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142328842320922066958) (lf 711647911599128592) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1679563) (lf 918839889180065844) (lf 1679563) (lf 1679563)) (node (lf 15638257831) (lf 108862657576996) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615582834823) (lf 3309933) (lf 100615582834823) (lf 100615582834823)) (node (lf 7852171301) (lf 7527028270378879615000) (lf 7852171301) (lf 7852171301)) (node (lf 16174948557) (lf 140747420688404) (lf 16174948557) (lf 16174948557)) (node (lf 13503521126143666995246) (lf 135256305746036) (lf 13503521126143666995246) (lf 13503521126143666995246))))) (node (node (node (node (lf 1597575) (lf 62129722695761) (lf 1098987172541661254) (lf 1597575)) (node (lf 1677910025) (lf 3383707) (lf 1677910025) (lf 1677910025)) (node (lf 65424633159703) (lf 864791194214252568) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718232147) (lf 15838699628) (lf 7718232147) (lf 7718232147))) (node (node (lf 84122371432583) (lf 7986815065) (lf 84122371432583) (lf 84122371432583)) (node (lf 88255274414894044026257412) (lf 1080950779504255006) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 6346436652957855711262) (lf 12953575583) (lf 12953575583)) (node (lf 1008925627905540248) (lf 8560027915313891016712) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7526974222789667537028) (lf 3375377) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154485291) (lf 131954281152547) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 8264925065921484406828) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876131) (lf 108861583835156) (lf 1876131) (lf 1876131))) (node (node (lf 1220629) (lf 3457353) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 810727103401459728) (lf 97318524526761) (lf 97318524526761)) (node (lf 130305886871749) (lf 963880284305670216) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789159081) (lf 14496956504) (lf 132506789159081) (lf 132506789159081)))) (node (node (node (lf 4630683653) (lf 141303419347153) (lf 8560226106682844512324) (lf 4630683653)) (node (lf 118757524668552) (lf 756694357796782104) (lf 118757524668552) (lf 118757524668552)) (node (lf 450613) (lf 8265105198911463276568) (lf 450613) (lf 450613)) (node (lf 48934106488855) (lf 936856485035114564) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 7379454317793767399558) (lf 140753864851644) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 30239724199943) (lf 1008900885470511148) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 8264952079822667284510) (lf 565315) (lf 565315)) (node (lf 1728667) (lf 8560181037701221892104) (lf 1728667) (lf 1728667))) (node (node (lf 87420906365067) (lf 3490077) (lf 87420906365067) (lf 87420906365067)) (node (lf 11068316684945203691532) (lf 131948912214083) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614661) (lf 1008900880974118956) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693605) (lf 7305793440084505690132) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516339658901) (lf 3408215) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751733905) (lf 918813494458548240) (lf 106114751733905) (lf 106114751733905)) (node (lf 16040730827) (lf 1008918473160163404) (lf 16040730827) (lf 16040730827)) (node (lf 62129722712141) (lf 118760544075846) (lf 62129722712141) (lf 62129722712141)))) (node (node (node (lf 4764803079) (lf 16577896691) (lf 8707836094666878156880) (lf 4764803079)) (node (lf 121506572181645) (lf 810737553593761820) (lf 121506572181645) (lf 121506572181645)) (node (lf 1007659) (lf 6715389547731715719196) (lf 1007659) (lf 1007659)) (node (lf 135804116164759) (lf 1098987168984891462) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 42332338626571) (lf 17248952545) (lf 42332338626571) (lf 42332338626571)) (node (lf 8486322024707362447522) (lf 105565196288035) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907840344261) (lf 1008893184392724510) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338135) (lf 114358605185036) (lf 6510338135) (lf 6510338135))) (node (node (lf 6420178585566483398790) (lf 3260711) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130303739076749) (lf 6641530507245635469328) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013001) (lf 1080969475363045422) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 135249997512726) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832446984211) (lf 3195235) (lf 47832446984211) (lf 47832446984211)) (node (lf 16308936883) (lf 7895909108658213191704) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418185) (lf 1098963530357309448) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177933) (lf 135254426697816) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 13356032135) (lf 2023543) (lf 13356032135) (lf 13356032135)) (node (lf 855771350710796430) (lf 756694358199435294) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559221) (lf 900825489059938332) (lf 12953559221) (lf 12953559221)) (node (lf 53332287332425) (lf 78074452492296) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 95117487743115) (lf 3482023) (lf 95117487743115) (lf 95117487743115)) (node (lf 92919941079177) (lf 109964250579016) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430052551) (lf 918839888374759464) (lf 14430052551) (lf 14430052551)) (node (lf 123709823844560) (lf 11812323342) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 114910844559501) (lf 3506491) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524510351) (lf 6641584550441164013584) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663115) (lf 1080969475765698612) (lf 1663115) (lf 1663115)) (node (lf 16577781959) (lf 130852890460196) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171532435) (lf 3342703) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702322573461) (lf 6641602569237720039448) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027399313) (lf 11007123492) (lf 14027399313) (lf 14027399313)) (node (lf 16175194343) (lf 8560036937906308562980) (lf 16175194343) (lf 16175194343))))) (node (node (node (node (lf 1335443) (lf 1657386792527921232) (lf 1044953872617767000) (lf 1335443)) (node (lf 48929945329673) (lf 105564056190992) (lf 48929945329673) (lf 48929945329673)) (node (lf 135801968418967) (lf 918839887301017624) (lf 135801968418967) (lf 135801968418967)) (node (lf 1089988771729391762) (lf 16510050422) (lf 1089988771729391762) (lf 1089988771729391762))) (node (node (lf 110511187370119) (lf 958569) (lf 110511187370119) (lf 110511187370119)) (node (lf 125906229469349) (lf 878297596123529256) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564855) (lf 8855193846986918133790) (lf 1564855) (lf 1564855)) (node (lf 761931) (lf 882802293115224072) (lf 761931) (lf 761931))) (node (node (lf 7527046286980976582788) (lf 3358995) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11745468587) (lf 918844280247222339) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 8264961094718503436332) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892515) (lf 129752305074196) (lf 1892515) (lf 1892515))) (node (node (lf 29139004497941) (lf 3457357) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 8264961079325340647440) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912724033677) (lf 963882483328925772) (lf 114912724033677) (lf 114912724033677)) (node (lf 1049465172316979368) (lf 16376004724) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 11074084997) (lf 141303419314353) (lf 9002983993249698086980) (lf 11074084997)) (node (lf 221195) (lf 105564056256536) (lf 221195) (lf 221195)) (node (lf 3557105689) (lf 6346391615862070296604) (lf 3557105689) (lf 3557105689)) (node (lf 103367511432038939215151174) (lf 1044942876092203076) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 2885787659) (lf 17249001711) (lf 2885787659) (lf 2885787659)) (node (lf 88859811120682653817520134) (lf 878301994572759086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 900825489194156062) (lf 1614019) (lf 1614019)) (node (lf 6510321749) (lf 1153035862943596552) (lf 6510321749) (lf 6510321749))) (node (node (lf 96216999387271) (lf 3440927) (lf 96216999387271) (lf 96216999387271)) (node (lf 11068532865973856010252) (lf 5756068777307456864272) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119311039013063) (lf 864790096179003438) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906709733) (lf 8560226080294565445652) (lf 15906709733) (lf 15906709733))) (node (node (lf 702645114753925252) (lf 3391835) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7084346957107568115856) (lf 1080943082922999824) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16040730767) (lf 1008923970718318676) (lf 16040730767) (lf 16040730767)) (node (lf 62129722466349) (lf 17181491270) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 2617434119) (lf 16577880243) (lf 1153040265822011472) (lf 2617434119)) (node (lf 990895282651873420) (lf 105564056289308) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548459) (lf 8264916049926136627228) (lf 1548459) (lf 1548459)) (node (lf 1108004270019068054) (lf 972891876976427088) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 15944059559941) (lf 17248952513) (lf 15944059559941) (lf 15944059559941)) (node (lf 1384489) (lf 1008905283517022260) (lf 1384489) (lf 1384489)) (node (lf 1026932878649893058) (lf 6641611585233067819048) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 53332555800657) (lf 130851279847436) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 44531361898505) (lf 3391789) (lf 44531361898505) (lf 44531361898505)) (node (lf 8707709976289488486540) (lf 702640712344371216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7969930299079227113608) (lf 963865983540953134) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 1153030366324899862) (lf 7449927719) (lf 7449927719))) (node (node (lf 84023517438318590189256710) (lf 3178857) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8929043885775664726162) (lf 864778000074522648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418129) (lf 9396248588) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906676909) (lf 135255500439656) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 22541129293831) (lf 7986798647) (lf 22541129293831) (lf 22541129293831)) (node (lf 1351843) (lf 105563719753758) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 1008911880117026844) (lf 12685058221) (lf 12685058221)) (node (lf 5973385241) (lf 91268592222216) (lf 5973385241) (lf 5973385241))) (node (node (lf 112711552835723) (lf 3178761) (lf 112711552835723) (lf 112711552835723)) (node (lf 128104447402121) (lf 112163273834572) (lf 128104447402121) (lf 128104447402121)) (node (lf 118210990497927) (lf 1080969474960392232) (lf 118210990497927) (lf 118210990497927)) (node (lf 843877) (lf 127552879132686) (lf 843877) (lf 843877))) (node (node (lf 7674638247921714299016) (lf 3178821) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105015240155279) (lf 8855193839290336739344) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928820162629) (lf 963869282075836468) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 107763280150566) (lf 1908841) (lf 1908841))) (node (node (lf 118209782210711) (lf 3391859) (lf 118209782210711) (lf 118209782210711)) (node (lf 1098981675319574692) (lf 6641611576436974796824) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123709085556937) (lf 1441947) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194287) (lf 8560262117887677497380) (lf 16175194287) (lf 16175194287)))))))
set_option maxRecDepth 524288 in
private def p37193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184286863d236246cc0f051b78d3213dc34951b58e9a450a847c4bf211d077e25c84f303be46ce203898ea3631d8431e84f2a35f0244482c9c5120946b61148067016910be3bb806b0a0910b62168463085d46ae01d816b22e546a63a0879ea24309e4890495784f6255a4aac955122b281448a51a78c9e14128d2c00b000e080a8d1c0070409468613d82e7057a455404849578eb6017c15f492984f6061c109840f057e07844ab840793ea24a2201c40708ba100a8cfc4f70cb5434e03b90d2a33b17e437d519b8ff6231a86fc4a321bd466624f88ca841708741118f1a840f082c0098206a32f465c17982ed1ee9465e74582ef1cf9465613f80450551464e2228c0ca32315bc2e5518fa31e3c6c1098f52a31f088410d8f0aa31b006407e9094a3171be42ab86faa313237437d496393fa258a066c5cf0b9203340ab5187862e0dc28c2c7510561460e0628114a303052c011517f8fce172216ec49d09420b728bec49b084d45ee0c58204a2f3416482a881120ad2f5633c8bd49917039c64549e592f62792149c27900620cd414951778316070a8bac0c502ad45ce0628118a2e3215c43a50a58486429435d516f850245b63bc82dca2d71bdc8b4c6b10b91459e1d584b092f311644be8978a2cb0d6c1b18321022d09d6250827484bf090412f50f7818a045a815d0f72055375e14183210045374e6eb88931ba5452e02b914aa2c7104415f5161892a12aa472c8ff11ca2624278515f802a1caa8aec76509e312e427844df897e137a8adc4b900c613ca8acc3d308dd455e14087750e5545564a888fea2a7064c325861ea2a3019488f4947928e453e5098900a29b25444ef514b897213c404791499312451e50888fe935f283c4d75145901a055c2e55143897e15448a0c04109c944fe395885d0d7544f63b4879aa27710f46c65139887a360a506c9c90dc923d647a8a0c89a712dc26944ed897213b289bc945226b28444c451339ed63e641728f7ca26309e4149512f80ce02c2896ce1f1c1e225c709512b896e1cc428f84d2a25324344a451278ade16aa892c34508dd448e42c86baa2430fb439980350529447e18f80cb02ad44760c581be84ef07b413b411f894a233208dc11b0012047a88dc5dd02c9424624e9090a233223446551178476123c0e682688d3f090c13945918932236c465877108fa1b3445d87ab038d162e2c5869f0b21445635f86770dc1444e46d911189322332885c643127f26e449f44b58da222ea259c5751002233423287b2838f22e445d88570e8e1caa0e0c1c10016071a05cc4b508b612ca05bc0b9000e02da883c04b09c123a648088e7800a23a447345958192165408c502ba03e226c81550f79146226481250e38946233a7c0c74309bd01fe029805500ae0144027807f1df23d3c7c98f8106f6443c7dc90f70ef2438a87bd10f1f720a0416e842521c722647de4ef58e660a4a03fc16100a6014403f8f510b7a3bca03fc16100aa0144027807f1f2a3bec7c1837b221e43747e18425010322647e5407f82c201fc03e808100aa015c028804f21c63bd43bd90f7220e16f4887910b1dfd441e3bd90f706f6441c885c8a31df943de26090f6a20f0a043bd837b1dfe150417e910b220e0b6a887c2810ede0bf416c510d87b611ba885c4c10a821db4282510987a610a2883c1f317d93bd62de8ef4a20b166c35d5103897e139c2f584e4a20328444f850ff8b6a195435d50fd9426251a87dc857111d43e61d1860ca1ef193c29f8504929f063423748f391e6253a067c247019d43d61bc837508dd43a6365856f0bda16aa47dc9430dce23ec4e9493ba1d224ea879c2dd0eea1de446750f18ef20b6a877c28105b943b60c58202926f1b3c49b50eb863e0e5c1c850e18ade4382874ca17138d439e18f8390a1cb16fc2e38fb4a1c73e5477b85bd1f2543862f585cc84eb090c0aa8274a197090486550df901a233286ec2810ef60b72486ca051219436e23e84b0a1b31cc439a881ea1930904864492393ea248a4f6ca0513d9435e3668483117543565098980a1a71dec16d50d193da28144c150cf938e26d650b89b4a19b24c44e4495f942a257a4dcc8f51371430612090c0a1971b4c864c47b04bd431e1cf84ac930b26144e2894ca18b1b442d8507b8da641ea860c6d52181430e4c08a1313c14306244825e9ff71e1c1448ffaa17f0e7c25550bd863e0e3285dc76b0f311e8e44f88a11f9d1e863d0870f0f4527ee7ea88a31fb923de47b89faa17311a41ca50b7821e097a85ac283050a11ba859c31f06bd42c624387e3117942be3c3881ca15b224c4488fcea1570b947bc50a991ee246c0b24931942a24c2853c29908fe0d62852c19304e5428e26184c50d75428633486110c55427e3088642a13b04441508360a1370f4c84cc31f08fe11ba84bc481036e097247ec8fd136a190a84ac25f04b612040e15093856a3df2848c24303d609ca847c74d09c942364a2895194222542845c0d102c942260958ef693ab23944ea870c92d327f44b44967942e259a843c18b004542161218274a1070a741875081942e24ea83fc477095541f638689df1422275283dc241022624de242825e91f323e449b50798472038c128907782ca24c450a891884bb090412e46eb815a08da374c6eb0d361ba283ac7b308da1aea839c5750b91) (ReplayFast.packedGroup 6 0x49a641f87a0a4cf01ac50952658ed2173a931c49d04dd49864ee85cea4b715cc06752538b02134a908d21109a548fe86192298e621e2a905c7730a09480e282870f09c947e68e191d4a3ef160489550f3a1e645728f4c6b50b95474607a8022942f062c50b917aa3731b3c12d51a18266255415e50f39326492c15e50b786fa42563ba82d8a0f312948424ef5840a285e104849d210928563bd850494271db42824a11825a239a507c21523f1281e851923e83bf01840ef4a0580aa4682501c2412129280623a907892b7018c4ad49ff8eba47424fec063240527ee14090f28f471e8c4fd49f5897e49824f3c06f24b527763b4922893b7017c8fb49d98e7e47a24e8c4bf2371273e031920a938b09e477a45918b22444a127c239049d099611d826484d708ec13549c38da642da148c27905210a5e13c8296851f09e4147429584f20a52128c23904a1094e11c8252849708e4125424d84720932267c4b7099d134625b84d084db08ec1364269847609a2133c23b04cd0b0613d82c0857709ec15d44f3897213ca15ec27b057913d625c84f492fb148c929494392fa250a49cc97d127124764be891c91db274447649a193a2273a4bdc9d1134123c64bd88f0920f25ec48348ef938a23ba4c8c9c5132124ae4e2892a921f2714487499f93fa267a4cbc9fd132d246e4fe891a8ecf283c3b34995941e26524deca151379248650a892092132854484499b942a266a3d4ca170f5125ce50b89728313285c0c440c3942e030a4b5ca1712d527064fa8a06935328144d4490b9426242a471ca1111c521565018854937f280442a49bd93fe21523d4c9e70f511d9e4ee87668e1b276c386497793b21c32356c9c30d5925d64e086ac92e726f43564921937e1ab222cc97708b1247e4ba8458921325cc22c4189923e0622476c9210311030e48480c2800b23b400248eb91d60012471c8e3000923be477800491e323c4002514780ba451a8eac06323a910be260842e85bb0a0416e518584fe4612149c7370525454e2629152a2bb018c8ae4277848609da890c2ef2241441e25f91069f0312fc7c04937848224da0cac24503290cae141832a85b30a0416c42d785020b5a12cc24104b1096e120825a84c3090413042b184fe0ac2157c27f055d0aae13f82aa855b09fc15642d585020b52270c4bf09c1139e25f84e68a0b130428243df850a0f7a30fc4c50c3d0aa613f82a884e3090c138426f848609ba271c4bf09c543c603990f0a4571ddc91551ed80de47b288cc49f2231437603b90dca1631b44858495b89721d948ea895b12f6264c8ae867309e949862cf84e2a4bf11a42328428a4bb078c011525b85f605bc059525982e602ba09bc13700450d8e034828105f60dec16c435d86ba117c1b152578d62173292ac7ff109146ce29191b2a4a700dc8d952518a8e1304326842ea49f1ac42e545a58e92169284dc49b213549361f081c2a49725ec4ad51f585d247d28a6c56f0b5d282e8a6878a925b282c49650f18502109487851bda37a1e2a924c6b50cc5491e1b28132a48b15bc2e4518d8da64632921c627248327244d6ca15135946ce25b8731236548d625c9234a47f448c35d81930c3d135625b84d4857f09ec15f51f584f61d6c8fa51d184f6451c1b491d091cb1d64472523d82b6023a8b6c073050210948b6523b8eb213c291cc029043e024291bc14d004548d631b84f293cb241c4f2878aa46727944835231901a438a917c981012148b63659224a34f01d48d3522b898201d432c85049253017c4945229860e489e415879c93d7284c4f552258ade1aea488ca111221488e2b791bea44308ac01e80b4a3a71d0c8e9521f817604ca4b8ca1712e211628f0c76d23c1487624c88d90961486e38c879aa433044c0df5217a3fe451a90ad20f0119480e31b9202a4271cfc3d588210fc9484637f84f0a41f241c4bd899309df12e427752038972480a906c48307f9480e17387652406482e20791d48ec7017c3b18928a41308ac903c03d0161473603191cd23a9434e14090d2a40b089405a51cda39a256a272c4bf09c9480e8e184f2a40313c48ffc133122a26328fec74123f71dac3cd51e38ede0bfc2a991e2a3f300dc311818709aa07844bf8925942224928fbc7050dfe47d620782bea3e71ad432d45a5897e011c2d251cf80ae473c04851f18ade173204ac27b012947be42f846e84e709cc8ba51a78eda13042a291a6a3db0dec88751eb8e3a1c7c01151c3a38626422d2c5a709c516662d285990d7547863a191e0a38f194c35d4989a38e26228a3c75d09e127c68a389f0a3d30bf441a879a88471074211846ea3cf14ec3ce4a0b92f6282a4ebca1313ae1c3216dc28105b547963b6853b23c71d0c3cf5163a39e023204ac76322c5024e3d587e48003024c0008094a3c314ec3cc51df896e00b426a51d3897e474a8eec7652295476e498893ca29f0c9c2374981a29e260212ac2550389476601691baa3a7012c8e951d78ede0bf441f879aa3ab09ec3b282bea3a7153c27251d19322470c15e51cf920e47364bd899322b9472e1be910ea393129434f51c7942223fc048435186a20d0c23751c5a1aa262a8e1c9c512b147061a985a7023146fe32586baa37b44d44ef51bb896e1ce431084d4a283130429e9140a373215c3a6872aa367188c26a51b1896e)) (q (ReplayFast.packedGroup 6 0x4fbe0f9842aa7db12649f5c8d5095d4fa62bb80cea7cf06dc12c53e58e960ab29e6c49527994d063a393410fc94f8e0c793e190ba187a9efc67918514f7642f934aa7b711dc25753d991b61bea9ebc6cf0bf50aae3a582aaa33b1b3c8ce53d58b1a1a9437043b991be0ee405c53d38d7e19e437053d18e9e1d2c45e50cb8212432a9e7c495074e12c29e6c3a520fd4f2e33c862aa7930c5c19e53c7891222ea9e2c56f0b514f0e0cb8628a78318443348642a77f23748ce53af8aee4eba9dec2cf22f91f5647789768f971f543e5872aa777124c25553b985320f541fe53b7876648729ccc6cd090e234c24f88bb119623343e79398a76b127c9d9c7fb11994e5e243939681ef040c07b53b1863e0e6c0a3880d09460e4207bc0f700454ebe09d80cea75b0eb414c8308a7571d2427253a98592109a9d3c6cd11714e9646986f8a72f1b349cb53a385ae437440385cea7431dd416b539f8ffa128c1c6806f07214e7646988baa73717e437b5361890a4d829ccc771038d26ce49c89b2a72f23749be53618d9e4d829cac67919054e4e3c3881ea723126423c88d509624e3e86086d506a622ea9c6c1b708014e2e14c9387271322ac1ad538785320ffa9b6c47907324db29c2c10721814e0e08382588bf717ec37d53818d161be2814c78720514dfe0378022a6fb1f6445d536f88fa4dba9b2c4a126c94dee33786e8a6f3448c43a5377833e093a9bac40526e711a41ad53718d4a16329b1c0ef26c54dbe1d2936d892a12c29b5c6cf24f14d8e264936926c6162a9b4c4710d8a03bc9b3c1a904a54d960a19084a6c7267c49a5361820e097a9afc49320fd4d76161838aa6b7124c257511b81ce04ac135911b26b3246c4a0535780aa14643b28091229213ca9aac22522f54d4e3a2803f05594d46933854903e602d2933c54924cd479e3a191e6a377087497589470001261601c9313130a46ea9a7c043038a090412b86baa10f01b4843534d8eca0af29a5c18d07bd4d26998846e871301bc1c443cd8e6600ac48088ff21fa25444e282950b6611c418b83cc923f024403f8000879b1d6c02a85b3057e0f34246837112d2247a414c8290f394d1e0168223245e46ea9a2c7450f3546ce0149239130246ca9a1c54f09c949fe312927ea12b01bc84a4255808609540e290b523a14d063908874a67f00a429292cc9423011415641dd91fe24944a8890104f64b9420781870e0e0aec50881dca67b0fb414752af8a964aba99dc9470529493639e924ca58b216c1ef4255808609523a8c751009a4b1299cc0490e9e0fec1575337808e138299ac53909c14cce3a8804d09cd4cc63d8832aa65f00b4048532d831e187a995c7210e2221d2983c37b260d48f6013805124794ca62a584e4a64f193c29c8a1493cb009c3ab8161102a279404753258ea2013427253238b6a4c8632386baa563011c95841ad835a0a5298fc223000146f63ab91bc93eb1d0c2a689f4a63b0134963531b8096423a4fac04713e94c6629d84e4a58f0be496345c38b861aea989c3ef26254c5e3a08798a62b1cf426953138e760a52929c73d24a54c3e3ae930ea62321042a6879ca61f009c0b0914aa61b21043d0530b8ae21eca984c3d308554c1e0b883c29247141c3d041ad924606b2982c75f05794c0e94188fea6031d0c2a7879e99e310b42078cf0a5ff1d7c02a815f06d2023c8aa82bca5fb15543d052fb8eda15143cf4133817a0da409952f980e64b1a97bc77b05b14bd61a0846ea5e7009c0ad92f180a2451c8a4808ca5df01a405a52ed845244ba861c4d321861e2a975c03707da0a52974c55b007e0c148d652e78c6213d2972c05f081e0afa971c9af12e94b863a782aea5bf0f4c24d842aa5bb1d142a4876d0f3d4b6e0f38194a5b307946eb52d7860a00fc03492c6a5ab1d1415652d38e864502968c0390e7a4b341f692cf930e23cc14a52cd8c461352965d28312894a16942878aa4e71da493952c98e7a44c44c284d4a58f1dbc3a292c585b60b64157909b05594b0e3a882aea58321043ce52bf8ea20ab295ec04109c14aee478899309e94ae687e843705294ade03482fb015d252e03585490165248e491894aa56b01042a980b2a56706dc24086d304b94ac62cf84e0a35700e4399878b13c2435487e84d3226215e419691aaa55f167c306524d8072493414a45b38eb60bac15e45ad8b5a1ac42d9528b806e4a2a956c7db10910e261c492ab8eea43ba09bc18b026e45ea84ac38921294aa601181f502ad48fe91f91f683bb061c10981dca46b018491a52a786964a963d79290a547124c25649a5806616044d2521192c6247a4d3c6e5124227224d2c5e9134e269486a913524214a861e983fca53f1de416c529d864e1caa94dc39108d20c94011819525331ad42e652978d72172a94ac4e90b9d4a4e3d89291818e0caa947c6850cde30e2946c497210920863b4873f10421e6a895c57f22554a2e31184d0a513127c23752878d9a22d28fac05f23e9496601d9258a37b13c440a91bca50b277c941d13522b94a0642e888ea3ef00cc8fb527f8e72135293ec45b086123ae4758132a4f701043a184e2a4f311ec12e5277881e473293ac7ff0f4149ce4138798a4e30bfc03480b291d72454475526f80661d648fb91c5a38a13ca936c2fb00d242da935c7492299480e020806b2405) (q (ReplayFast.packedGroup 6 0x32fc24584a31a9a2e8c0958d990db209ac4a0891b2992530aa66c6791b29532624c8ba30946174c2f385dd1b36364c3fd94350ade53168ba80710b91530e068849902ca2e8aa58c6c10dcd232625187fd1191529e03482fb01654f9601f830127c90d5e02283570561526e2b786bb0b3617322d1c5970b461aea962c74722ad471601687310eb24714048890111fe435489a84d50cd213ca8e2c759005a1cc433f8675238a13520c6c18d258916ce02a85b2a49b43f492654978096139aa46c0390e7a1352303c76f05fe49c4303879ca46b019c0c582250411470e91a91c325c937a66ee815b1bd10fc61f88294a8ff1d24a464a0b94160af2983c5eb2321491e39e8039248d4bae3cc92cf861602ca879c06321e527fe03189fea48f49fc1f892cea43700e439e9130a3f70be46ec515f802e457a715c7ab1c5546ee2a6947ea35f2d5c10e91af129943ce3b290f29cdf1cf48dd4b578e7a4baa59fcb3f168206845ab4b3f8352068c59f4e51928a24940f04e3f9c2a38b63a480470b4e139a715c4610d6638a445f81c69c53119c23586b710c622ac4654e278e62134a6f5c88d0cc5379e29b947e9b9337246ff4dd9808a530a6e5c73f2935372670a8dcb08ce37646e487e7119d376641a873f05be47ea6e4c2df104237646e482e71c59376616f873f106a525a6e9c04927c937266e494c11156376a6e4d4c11b9220d439f82df23f6374c6ec4dcb9b9638526eac3530b42046a6e5d4c11b9638a4a648dd49b9753046e58dc905be4f941a78045000e009402690b71c5620ec9838dc72982372c16f8deb1c4e01441798e631bce38fc2928223017a056c04692f111fe3944488924725ed38ae6e582df000e42dca684dc9a9820b7c35c86b3299a37243a593e5069e011402685ab2436372ca538e6e9b9738ac6ea82e91b9539be35c94cd1b920b7c9f280072961389e1798e6e9bd70bcc6f54dc9a99a530416f86b91b92529ca6294c91c4e3752a62d4cd05be53046e494a70d7238a4713d49f0a8a172a6e4ce271b920b846e554bf8482091ca62521b906a486ca5f54d18d72529c2e654878096521aa67c1050b555336a608dc710760b7c97e82f31c25389e17682e71c4d38a61798e28a9971d2426f4e2b85e60b9c71554c985de0bcc6e44e299baa0bb4714549f906a1dbca4f54c7844a02baa62c3530229530e3a58357055927663b789d8a983530ca608dfb0ede27646ff54c185be0b84a6054c385be384c17794c19bee37fc01f93e4a97f20d439f87e4a7cb0d3c9f254bd930248e28d8c187042246c20d6c73b07e206b2a5dc74510820c0c3ce54b9928e4482a4ac74d292942368469130a96f143c27854b580860452a59c175007602caa58d0b70b9952be35c82470486055c1c085c880030bcc10b8000a94f0dec03790b7294d52b6171808ea9571d7c40a851f05ca48faa4cc06b0082526429e871709c546861b4875f23411ffe3ff8390a9531cbc175878aa94f1ae497b85c8a94b05846ee52f780ee4bdaa51c52d0e660bc44f2530f8a2a4c3aa50c57d12e5527e39f879c93fb14644fe4e4d843218dc9ab4e339c66527c28685231c9938ce7198e3f0a2e38eaa4fd49f1ca151dea3b8e02a93f142c731549d89821722a4dc8310f3552661228247097e010401154978ede1e6a268d0d511ce066c26854958a96137aa49c5d1048e090c2fb8156a25344a4079546180925182a41c74929052e060778b80a9232404045548f910a232aa45c749291552362a59482a4030174900548b8b3a024a279c05709e552261fd81c4a2af1eac8ab5487848a09040df547f8e9251faa42c7ab1199520e2ce84dea9030a841ac547f8b3a138aa3dc05705da51eaa3ec2e728f7088c04851eb848a091c8f5547980a6084404554779c0e1434709547589a62604047543b8db250ea71bc76f05b13796326842a9bc737942c1857f1bc537966f285851c6d51ce3ac914aa8e3073c13347518ef601dc3a8546f81de0942a36c2c3062151ae1418281071551a63619376a8cf43040219406a8cb07dc0fe8022a8c71a64330546187f6507aa2fc325072151763e987c90e55516e43888730e5551660428168a0fb1f043dc907ca8af12740ff869ea8ab1c6c3878874a8a712740f5826ea8a307b434f544f893a07ec137544d8d8650caa25c6c32866433437254498d8650cc86686e6a88f1ba4a22c165288724744e954418e9a4c6c272943f821e0982a1ec6b50cbd50ee135833f92761b9219dc33f089a0ceaa1cc1210ba150de92485d0a86b17bc8f8543388ea038c12854318ade16c2411d0371d7a143c82440939046024aa17c5210a3e3b12a16d03b1d6214b4822542b859210b283ed07d0f1550a61d08180a84f4c842e55425891222e2a11c6490d755086308866b0c554f1e36a93c6a80f1b54a03541f8e9e0ac2a0ec6d5212d506e1648308a833140c2e84393901a0e3e1c98465071d4f9e24093e6a82f0b0c21654158ffa503a9f7c88d27dd504e0f88234a8231dfc452540f89462332a06c6cf212d502e08490c0a8131b3446986faa80f122412e5405891243042d084b4a77f1b349df54038212096aa00c77905ad4ffe30e8194a7fb12541e150bf892a42fa9fdc03d01654fe62f686f6a7ef11f445d53f58d5e197a9f9c06f05a94fc618b87bf01de0cf22fdc6cd0bf5) (ReplayFast.packedGroup 6 0x4606138815182a24602accc463119d565e1d794c2ab2b1244135523782a648daac9c24507aa4262ac8c68d0469053e35181c90c56199411a4149829e0522ac7c2a10372100aa1fc1bb287d563618580690625562e09584912a4d4e8e9f993a2ab13258c49a5587824209c2ac2d175000e45caac1c07305b156060d981bb004555fe0108204aafb11a41c6557b9bfe42624fdc9fb00de421290cc043243155e618a846eaaef3fb47f088111fcd55d6234845f08da4a72ab9c46908be0ffa0a4c149004555c634f90a5041155be056830eaadb0f5c4314abb87fe100402482ac956f2adc55d872aaad7128ca97831f02aa53f487590f1072955a62ba87b2aacf0f54011556588fe426485a83d70e55558e422884b0f2e0efaab0c6d304c154ae445952aa50315bc2e484f909ee549435d94c5094a4a04467555f8d6a1722aabc38d2aae0e422b8c5710ae60caaaaed0e30d761ddc42e8653111d556e251888b110e4a7685a929d08dd556602292d4aaaf01bc16d555584be09740219172aaa73b4c7ca815d1ded554688f9175214d553e0b08ed2a1cf128c873554d818a429aaa5c3d708dd36de0ec826499233244a688db6aa931c4c387888eaa8f5444202554588de42d4191872aa93b130ca4e554385460d72aa0c0af0ac154fe88087ecaa7b0064104553b8da63f342d0825eaa731b4c12f85a11f2954de7408f7d00d20b52a9ad0df2a4154ce1e28fa2aa63032c195552f894a233aa96c8090e5554ae443872aaa530c8c98555278db609aaa92c5eb2299548e242811306bd54861e38fa2aa3f0484842551d90064c2aa8dc49d08dd54661e994dcaa2f076436d8268aa2b1f9c1b6551389f6173aa88c46906c11fe61ae8361063e0f1a3fac7f50ff21caaa85c2990625539e18f835aa96f039ca2c41dd80be077288dc4912235279629689e4934b14244d254a9aa12542a8e2c50d2389181e2ac8606a3871d948e151a180b64682a3ec75b295151ee02a947ca8f31464a3d53cb8d7e4f2a8d9c5232365485e02e9216a37b144c8de52f985f24be291fc51f247d49be289926ea31b00248c654418e9a5102935c56f24d551c636b94e687e31cec1f8541b80ae52da9f7c49f27dd4e3e04e941aa71b1b6ca385387805251e29bbc48127194cf6243938ea62311cc9bb491f804e247a966c47f270d4b2601a933ca4a71d0c98851c18062494a4dfc039259123b601b92cc9153011c8e0423d847a23b20c4c23d03111ea645487a8937b229c4df4855914e215211fc8a71379030e11f80c2aa1f11d4a3754e58d9653926eac1771ba94c5601c9314a93f0bf4a4f534d80c64d329f6c47d27d9479e3b691e6a3b314948ec527f806e49fa9aac06726a94e9636693a4a64f01d499349c38482270a1abc74b06ad06361fb818ca92f1d34a4b52bf809a4afaa12c6d528494d4e1829352a4f7154c93d4a1580ee28528c2c04d230954361208489117a1f743e686bb0c361caaa85c11f29be42443b8888eaa13125ca2855078d82176c373546f8d9251baa82c6c308e61a1437290cd28d1540e12f9467023145f6161917caa0315bc2f685cca0fb1efc83e544189be1b4ca2054ff8d8e50caa68c6c929a153f6250815504dd53ee3bb86530a0949ae93585aaa9f30f549bf54f7820e4f9aa7ac9c70dc953ce36b86c30dc953c60ff9262a217442c13454ef88ca116c1d6835aa9db09ac9ac8166a9d71b6c0e78268a1b7237c86d54e9828a4212a73c667213d4d7624d935ca9bf129446554dd83d6127421354d78ff6047aa61c46908ba4e0614c835aa6ff0e341c880c526fd4dce23f937307fd44e624c94c31b32128c6a684a5197e2e8c095848b29be44e46cb86db04d6250448d94dd27021bec2e98164a70353742528499197e122c2518d4d174604ac89c8d970db609ac4a0891b29be535ca618d9911ae230c9c054dd89322e8ca6f94d72986366422d80d129ca53746c954e58ade17b42d751398932530c6cc88d322714e066a68cbf174604aca7281651b26174c2b794c50b5d44e6a6f84992986366424f938122723072a72cba31b36538e2ef8164a9bf1264a6186cd1b31535e24c94c31b321b3424c94c31b32537ca6b8c1d0d164e92a70c165122e2464840899b26e209aaa6bd4e30932535c6c984a31a9a129465f8ba30256127c6c1848b08b60734a708264a9c7537c24c94d71b26530c6cc8ba315ee2bcc2ef8d9b11ae466c442888928b9537e24c94d71b26530c6cc8ba329c6537c2ef91891b35537e24c94d71b26129465f848b094635345d1812b1b2e1b6c13589411236116ca6f54e3894a126465f848b094635345d1812b1b2e1b6c13589411236116c2e994dea9c3250448d94df82ca0344a6ec0e504be31daa6bc4992986366425184a50ade1b2c2f694d72756449ca6288c30df55316a6285cca9af17b4365856f094612942338009000e055c2e691911186482ca1386f4a993012c9d554c389322e8c252845b0dba5324a6b94c30bba364ca6dc6d304bd53262528499197e122c2518d4d174604ac36c826b127a24c463b944d1a4612645d184a508ca116ca6b85d30bce1774a648d9b1b261f6c1b093250b5953663f184b4a9af1b7424c8d9929ae1afc6ca54d7893212945d18d99197e1b6424584a31a9a04aca6ac8fb04d5534e2f7914ca9a3039412854c38932)))) (q (q (ReplayFast.packedGroup 6 0x31fc1a0829908fe27ecb3293ed1b4e2c541a08d552a22065c1fb81b90362599c12184a52c66566ab33d3ed1aaa369c3638b11162a331c09586d110e615bcb2896672cd3453488185b0accf056406894c5049a174c83b551196222c5414c847f07fa54441e983d501fe04446c58023091a02741168237039207a40f88665198e36acb31c8812b831844885c6db221527ee1a081592b820e5c9f68c7f1b4203940ac83412b8636bc2ef8da70d8e2c4458a8d5513f6065c0dc964d126a246c0b2812b198e1294af049fba7da05641a095c31b5e355463f8da101ca177c6d386c716222c5414c847f07fa5444231846907a6362c2469667198e27ec84290f72ca20284b31830eaccf04ac0b28917123242044cd82652b1609ac0e48dab0d4a08c4346858909923662ae0c29908fe5702b32c31f072e0d6ab28c8012ca1598ea97876b2ad2516ab30c4f90ac5593e612964f18fd5976363965cacbf45d400390f6ac9f06846d3510f8f0e443c7cc55a5a1a6174296cc1e904e1475e27b865ca21f1e6c3b5923090171b54860835311790d06405834127da33f496c839d1b5e33f423f83d30936426c3598dc90f6a22f445d88730f0e384c8eb964f0f350d069f696572b4a05649f6880b19fa0d0488792d886834fb4a0e8c7f02b2202c1e38d5519fa56943ec847f198e04acb2d83d311a20564a6c88bb1b421acc072846f06a20d047678ec705da454473a565d8342093aad2d3ed093e596a96cc43b1b15202e96c95a52cb90b6e40582db071559769f6965b9b1654de21d8cfca77b07bc9de52d9aa6e4b62b2cd4df023e1dc4ae8565799fa11146125537a7da127c67e8d551b1654dc849565583425082affc47f054257fa887c3d3221e5372b29c8cd11962004a955651900e516a97ac47f10e61f7c45b51d7a5ea475ab27c76b08515936072824cac9703ec067564989f2173ab23c7cb2c8b55a439556438c22442ab20c80d072958fe2088f8eac7b1434759563b8b8e1982b1cc3d3084d58de9d98d10ac6b02146e356338d3e01b4842563188fe06ec0868258ac5b3df477b83691f3958ae0a8826eac231ac42e852f588fe4bd2b07c56f0ba158160338202abfb44f43cd95ed8ed6233aaa8d11f22ea0d7aaa6c4f70b913be623483589de74b6414c960f08fe12ac6aa8ef306261dbc877806f00e609bcb144ef388fe12ac6c592d90532583c6aa8b11162a05640348ef9184a553466395510256073477995ed0405553634f95fd053211fcaf696112a9a4212afec29908fe00f401d95fcaa9b51946eb954c9df3583c034960525b20bfc86e847f0956362c6aa8159014202b46cc962b198e55440958ef91e0a3bfc20985171de608a477e52d9ac1e11fc2558d55162a056467e8dff2a6e0f4c23792d908561de416c806f289e58a677b95f18256331a96cd53707a601cc16c876f1f320bbc1798f6b1d020a8496c95f0aa6f0acc16b95370ede0bcc7cc560f88fe12ac6aa8b11162a58a414c83090616583c6c583d30852109c96683fd0ed657b403388570e8200f4011872b048e568ab07c47f095658b4b07562f807602c2b16c47f09563554b14829906120564050809d2c56331caa89088ac572c4458a95e0ac5311fc2558b1502b233f48498dff1efa362c17383d3084e3a0403395f103ca566a97ac2a30e820ffa887c3d3221e4bd2b13c77900de0b62887c24307a611fc0f581fb2be2443ab12c0650166588e0048156ac4315643d0561fa34a019c057561d8c3e1aea73fce7f05da0b9c7b44e7f9cfe0b8473e561bac360ba41738e8aac373e1c1798e7eac333f447e988111f9d585e1919568abe311fc03395f1015d578634f95e121094bd6215877905b201bc137510fa21e4bd48cb55f1854257c2b0ac47f054206ec1fe5613abda58460338208ac1f10f4612560d893212baacdc47f08de566c0dc8dd6ac1701b488f560980d20b6ab03c3ab0171408e811901f10224082b02c06922dd4aae03492aaac070b2c21453a983f64ea2af1c4a32bc558062509098abff04341ac509f8cd6427a4f4c9e90f8557f6853846907f957ee24f888d2bd157e60399436abef1b4c8a655f5a3d21972af9d40121ba0b540398660abe300f41fe55ef894a27eaaf6c3d503160ff2af5c88d119d57a63fd88ceab2f1f64acb55e78da2577aa88c47f2a220ff2af2c299075e0d72af1c80910065592af0c1e302a1521620184010e96118ca4287e4abbf15bc2d89525264936e62ef8db893ef1e043f8829511e627daaeec8bd28b6576e1939568aabf557c32e54e18bbe1b14a7052818bd64a02aecc57510021eca166c807059a233c3b5830eabaf047c25295d5a10a16fc7e655d389ee157aae8d0a3038d573e14e83fcab9b0a7420155cb8f6a22ac19c828707fd572691b8394ab8f21dc918551faa3e0592ae2c8d121bd570e24183af05321f64ae0d165298656fe0dc83fcaa7f1f5c25a49e9aa7e27a2aded0df078d56ee3fd94c499cb33940958c9cab730194036822eab6f0c9423755b589ee173aad9c1f109fe1982ad8c5d92b5f13242c554f988c611a4a7c55ad8d5e1ad42d855ab850e100aad4c2852acd569e3fe811eaad72034ab555a59bfe426aad1c32308dd49760f4925cab430194059559f82a24212ab0c1132ac15676252951eab3711fc23783fd0542375a854d0a91281) (ReplayFast.packedGroup 6 0x23540c455158bd62852a70c2b32a29521643b88a4a753039ca714abb90ca065ca104a119d3a28441fe4189810a120412086d5278e0624252811f216a1eacb2c4189957606240429425278e430458a8b111b4e36bcb288d55198e124409587b502b20344a708da1254b15bc2d094c4831302149e387c9090254fca12887310e21b5455d8241058e056458a8b111b4e1cacb2c8cc72766466c24f88890312362c6d581b70cd2076410392818d263d4a0c4d3b308c61204130958503121fdc9d9919b08c61ddc1fe85cf0ba20a742ca4e9d87fa1d3c2004d65893a10a26b0c1b302a1356e4cd89ad0b121aa43134c91893a4ea2569c3d32a352b3e0cb940695770214240960c8cd71b6c33596428ecf0ffc3a58aba8ae30c2c189806921dd0f2e2b8846e831337641fe40c1a54a11ba042c767090602141638159047203040c48acf11a20f14569847501c60c5c9408e9d192222f43da833d12ca23e4a1986a10795324618b80e308ea08e40ac86d1023637841e54ad38182599a256c6d109592b3e0c480c10906021445b88b90f6a1b446489666895b1f5c45e41899aaa030646a82c706820304241808502b222dc45c87b50d7a1b446488d3b1a66177c07284992222521425687ab2426065c1e187e52c9a0a7c49a83ff12360f4c0b28169025601ec65495ef061d030646a80c0826b55e474e40c1858e345c1a08d6501c611d45698acf090602141f08159116e22e46b087b50d7a1b44a7f8d5b125e24d42ef891b12c6267c500858d02d2162c19e833b0d520304028802b09961154143840307fe065c23183d3095a35241e182df052a251448888e3026a074c0c44c9188ea038c18b8c912b120cf23eac1b92b990ae60ff9638856f0ae415b87d4aa3301b4101528188ea24bc4ae824b25020cda74ec47507fe100414381971d390d0624c83409d3b3a741255281832e56aa587d14d0b522ade023918287970f2c1e98971091a362a13bc8cd1002201c55b4085a7da31fc9f688652ac6599c13b815901c611d416383c507c22c3c5898d55184a36bcb278da7062e59747898ed3125e010c04291830256598213bc0e308ea35546d78da7062e1b1ca7f892f126a259c4b193c904ee331c09584911402204c1b8427788ea038c6aa8da729fe24d44b193c90f7e368436887b5125e259c363831716222c540ac824304ee28042f288131b320dbcb2892810566546213bc4a50486048413882770ade281aab1c48327da2344a9f8d552cce11d40718317192224d44b1833d0f6a234424188bb0d7a54fc1638159162a2c446d095ff1402174c2ec8d992ca2558ab33c2c71a5559866128cc7210a1274ae156038ff615bc2f7952f24561722affc12b29ae331a061c57f2629021607184750d8e0684a7f867f126a24cc48d8963135e058c19e83370c5600ac042807d0f7a0a543548615128a030c47155f18bca05a2ac6c785103d324623a94ff1921559646a9651222153e644086110cd20764321516587a64fba474c8e901213bce15983089d3b562419b4e939d260bbc74e434191b24eca163c47f1de60d0416386d522ca22f43e787df27da4b3458a83d508c60a1418f83972bfe11fc14c835904825634a7c87692ac93bce1a09165259a0f4c23182c708fe202c779558d81f60d4cac68022abdb4cf47d15165858e09041a093ed162a2c448b283d308fe21fc24f95a2a2cb4fb48b295e5984a570e21e8d8aab2f1da4af6521991a24f1a8b2d41d058f0b1c3b3d3ed18fd0b1e90c87d90f6a1d9c85893ed058e0d046128da11b5e1b2407285df22ca35541cb8dff2136362cacb892f126a42044cf858d0d4a09d488b8cc6a2cb4fb43b390b11b42039436482c722ca565eb27964caa23266c48d858d02ca15a4a1c5165a4321f649f68daf0ece42c48b28da0a4331d9c1638341053211fc96684032ae60f541b08043037d45962ef893512360594090812b20f2331a3b3d3ed18fe1d9c3f187d90f6a219416393ed184a369cb278da11b5e19fc363964d01ca177c49a8933133e26bc4fdc58d0d5218aa3b3d3ed058e30945888b1508fe0d0414c96650ece10f46c583d3093e0ff443f83232b460d84122921890ff127c1e9887328b654acb01476790ca05649f682c70682309463f8da72c9e36846aa867f0d8e593407289351266246c4cf89af284218ac31786a90c26185426584cd09921d9c4fd8dae8ecf36ac5898b0f0bbe16340b481650f6e01f40958125198e23c4a2b89930e1a362c27787810fd621fc15c876693f70a6423f9597075e57941fe804322c90b1e1a0829927da056458a8b1118fe0b1c85892cd0806570c6d083d7032e36bc2ef86c901ca59346d38935133e27ec3da87df0f9e162c39584c91b3202b43c7830f06261de41a98ee311323b6a4fdd3ed058e42c46d08c7f0d920d0414c8403032e593449a891b01ca0564ae18daf0bbe4b3423195732b1e11fc9b98361072e43dc0b28d55210a57c2163d3ed18fe2c4458a8341053205644fd87d90f9e1f8c4558daf28b636842ef9511072e0b1c185878f2b3718347e65511a7da1f8c6d080e50fb236bc2ef8b11162a1f3ca2d88ab0f6a369c3638865068254440cb94972c9a24d4499891b133e26bc0b4858d0b1601ec35484c90c563664332878f2cc154461a0829908fe0ff423183d31de60d4c77249fba7da)) (q (ReplayFast.packedGroup 6 0x34e60428d37995235d2699c88d2461281628c87651409346e2f28d989a2f15bc1be960f2a2a1732654c4431849322e46a86a698bf219445e46a7a1be092a1dcc27504950dae24a90c684970dac66e824b077234aa25ac8d104ef54fc22d93b284970dac12588d51a55092e1b58d17049632a40958d3b096a317c0ac82772a6512d60428d1b18be11cc6458d3308ab53442ef907684ef126423e80851a3612d43ee82771a6e24f213bd58b1a72523c13b436b86d64fb46aa436ba7da31fc12593ed010a331c6ba84910256038c11c831706d624f4135869b0d4e1154a19486d893e57aa434c86910da1c32125c24b27d634aa69bc9311a6d2c3e36887d70ade2c3a6f0c6110c51092e12586a191a2535a125d3eb18fe4fac12580851ae9092e9f5824b1aa90dae07189312b3e1a84a19424ba7d605641e2824b091a33f46d78d8b088630940f5827102420dac1f2d4ff1b4d0dae18b80e308ea24bc49a89671236258c0b28163066e0cf4409807b050e3bcc1b7424b862e038c11c84a502b2092c67e836b2109092e0718475047250cc12586a107c90dae18b892f08aa259c6f0812123060dac022803b1de54846ac3816487cb0fb41f29211066d11562388454ab1356740b2546fa7925624a3753eb892e11f49f5559f88ea08e4498895f1212092c1f38336aa5b0b0c9ae838f08d254b2abec2670392505c8be88bf2af934de9618d36a6630f648be4387870e4cc222ac92f126a25c44b18454aaff0acc1b6445588aa0f8c19b41a583320694478556388360e2aa8bc3d908dd0dd63a282ae86e70dd492f436f86e611441b754bf91ee42ba961c4730d8e06a41275223891e545a43fc04d25850b1e008832a826b006c0068116810b0b1c241887f0daa021409a849b07a609042378325229e42d4a0e94bf22fa0b0cb3884292afe558c1ff829f2445558e24d83d3058610a4ab1917caaff501c0d994670daa120ca129461162a071c011876b00ce0c3aa5fc87f283a577243fc085026a126c1e984832b6e52fc8be82c3085221fcab1840107fe0a7488e556387a6120c4388873115622b4446888b117e488c12186b7048a1ae4102907522bd488e851955a90ff021409a94bf2ce20564163848307a6126cacf887f2446377243fc4832ac61b4445c84b50f9a57240428135297e0f4c8be95b7093642d4237837710fe41e488c80172afd558e042813502b20b1c24183d30936567cab155c9858e021409a94bf2ce2126c1e981590906567cae45671873e4d7aaeed3ed2cad573620083ff00924472adbc159058e0214241813507a6126cacf94bf217e45f4adf81ef03ca2c54588922300463774adb54bf82b20b1c0428483026a0f4c24d959f27da0b1ca5f8159079257269118ed2ab3f557408a959f048e5a0aaaec04500860ff2a5fc8d1058e120ca9f8c8b02b2046c7724135810a09d409a540f91a2569a911cd2b01c631fa887c80d2b99436e0af8e80826b436c09a95e4a1b70214508c8d521bd1f5624a83a721b504d62418085058e507450893ed1a562c545888cc718fe362c0718ddd221e128c9118ee10faa227c44a8edb1dc63b9445f8ed3026a0bf423483d52b91488e5888b15010a21c4439922303f622b4a07510f858e34ac071808502b23b4cae283c8942350742418085058e056408d86d11422331c6c5910f0ade59c4aee88bd0faa16848c1955d297e37faaaec80d0d7655748f4568591a254fa887cd8b283a0564163811b0da2120c0428cfd244612b445e83c91b5e1f748875223810a577486f4a11a83a120c04282c702b242fc911824708d62842911c085092a120c85f8159283a0b1c08d86d12d060f54b439685000e06e401d8237045a488c106568782b20b1c0428483283a125485f968307ae42d408d86d12cf25a1c45e87dd03f55a1e16381592cf2021443981faad0b056416380850906507424a90bf2d0611a408a918301925692b41d5b71421590e2e884f70c1957762478b11162a120c43888731156369c0fd95dd2462222443b8dab03b21b6c334964291fb53fc334861111fa24bab40c007037d59fe2418767117959f688e95fea96b100402483fe942352d4508567b8022001c08c5679803a003c08a56698da215bcb34559fab3e0454123846eab7f0a74adf56778076529ab39c4812ce559d6aff803f07f959ce0db8a1127cd59c686f8084acdf1ac4ad2d5a5072959b61ca90d32c1d05560aa94fd0ade203491885cd2c1e17ac915566b8e8a1d0420155f589ee57d29acd35904c9599e3908719111d59863bc888eaa5b22fca96564f864a4fa2b14c28305020e32affc3fd1d3a0ab2a96c385085107ee402952c83eb07ec0fa802285b70b6cae7c07307155736aae85d0ab57010c0228402ab3f11a419281150086573a16dc2db072155e64488f98aac7322c77254d38da21f5ca694c8b9916317c0728d32a663032c9984dbf8cfe36faa1fc6d504824f1cb2c87ab023d322e0718c8a9ac31b4c240943e831324c4a194085810a090424086d50312129485190b5280e519c6b09078aa73309433a8daaaa37187435d5277890206ecae743fba146567a0c4c189010a0b1c0ac951b218223441e295632af2595cb1482df280e1b54240958522ea0194038806d00de3a041848f931e9a3df41fd9277117a1454a9c5579a83a0212ab1cd552a37) (q (ReplayFast.packedGroup 6 0x143c82656ff85060d6ab7ed6f91d5a5bee2868eb4adf3146c293902ead3b1b0435f8d9c9ab31b0435f8d58ab531204ac095a92d394b6e30e92daadef4fcc94f9308adeb1b0435f8bb6aaab1b54aaa56f38e821d141ff56f1ade230843388da4ade319ec3338c229ec707444408f62990f1b0c36086bf190d5aee02696ba99ab19bc33c8cd496531b0435f8b28addf120ca2d88bcaddb1b0c35f8b5eadd71b442d4561d837e57fa1eac3d507ae5872b74c6d30b5145b68b6865aadcf072419f56e589220cfab48c4a52d221a7ab71c27f05020c3ab70c46308092db65b68b62ad9709fcb654b6d96a2543c5b64c3f81ca30fab68c6d911f6099ab48c4a52a5e514484896d12d215b7eaae811cadbb328ca878c44820b041401156db87a65b6624f8426adaf124467052db87aa4b6ab6ac009000e055ab69c5dd1b255b46394871f111d551623f9544ad9f26b431356cd83ca08b29cac68127295b2e1408308ad9324c4a8756c78922353a6f1cde31c294dd623f9374ad8b127c44391829cef39dc73a96c51dad4a263429288ad8b056c7434e7582ba057c73a56c380d600fc05956c1927609a273bcefb1d8e058473b50db9dee436c7ca433f8db20cfc13456bf81ce038c6235697aa56233a944c66f2d2d3fde1e992889d2f34745cd944b18e13a4e74b82f305d23a4a74bce9705c20bb47494e979fee0b9c74b56bd837206c40a856bb88fe011c0259546aa9f42b47ea50039f2a553c7404e99ad76400c1798e98ad770b9c1748ea6aaf319bc33c8da49f3f55e47cf56b98a0a1c6c30f56b7836206e491b56b583da1a3432e56b380da01bcb1c56b181ce5abe0728c58aacf42d4ab3846ead5b193c34856ab8cf21a045d856a98d0a19e45f156a78922123c6a354db8212536a5f8c67917e15a9649d826aad4719e45b7569b8d0a5a6ab50c49128755a7e64c843b1971533636c826692531d7c4944dcf8d0253326e6cdcf1b9a25c2b4ec26100461abc0ca569b8cf23082b4cc6b50ba15a5e33c8c32ad2b1b5c31f5693887a2e6aa9ec0112a795a460f695e10e4e1c74447568f875a029c0bd85bf03055a362eb958cad171c9c38a8874a853029ca145689828a41e2a37c0ef0f7e51bab41c2432d0609bab43c49729d1107620e90f4a67b090499e414f829e3e8a99ec6d52ba1053eb43814f02b24cf486f83c4ad0f58340a751af805a46bab06c47b2c19596668d96590e55588e032962301615a0eb03846eaa3356f4a8c534980320f649a4543f894a090424490b5287d59c608681b504b1581e20f9606829f053c7d155dd9da63a040ad8ef68497126412555bd8032004c0ab5171a2e2232a0a7c14f05be0564aee95bcacb3457c00e8156ac87171c2df855ca98353041b055ddabba58de23c960cac0f0644af5429d853a028418455eb90be0f7aaeed0df029e0b7c0ac83c31f4557260a9838ea6cf11cc3639366aa2b1b4c0da9514a66307949985561890a5582adbc1af280d53b609594eca7fb4ff4257559f81a24302ac4c7af2a6154ce1448f6a86330c6406a833caa3f04845f95515821e096a852c15921495366b3d962ea5b3054496c8022a27f1ddc89f548f8c22132431353eb8bb205a28b3c1a32841242618b8471121115c6387874b0ae1429699e83c497e7590c2e649c3a80e519c0e140c1873e0eac06043e992be24241f4833887f7090485a86d3138615bc85283fa829f2fcc0a78cfc82c7121ca6c414f829e2fcc0b180850d4e203485e4ef3890e11ba0a7cbf319fa058c243814e91fb16fc8a6414f97e6053c63f44558e9a21d21b7c5bf20f1053e5f980851aaa35d4239814f1b425344497908106de331c22a958b1b5657ec353436f97e6053c47e86a11de5053e5f9816306de02146ba94d911a2053a1b7c08517e6058c35380851aea0dbc6aa4ce581fe0d8222acd551b5e331c6d0812b01ca11520a7cca9198e42c44328d551b5e04ac2488da7258606a4363892f126a24cc840891b135e09941358ce5029d346e00d801502ad343624f93a91002233a685c7eb0f022072684c7cf0fbe54aa675c4a5048642d49f588ba99cb01ec0568d1b02cd0dbe6548da7258607ac138812121622194497893312ce26bc6d381a90d8e42846d5888d2a5e0dbc2164407880e07825f9ca110932058c23c808511aa53645f98cf318a633ac6848ce508e61b240728251126a246ca71963699e711e48b34bf382c60214a4786bd29fe342c6298ceb258606a449989af17e610dc6794bf391aa44648488d0d17e621bca1054ff91aa581aa47c4790932090c85a88d527ee4fae3e79658a7531caca958807119d0dbe15987e706dd2186430861d07bd460e1ed8428a17b0e5c161849b2179431e2a180b0a17f18342e55077abbe0d82779c49d010a31fc6ba8daf1b4211cc07294d10bbe24d448d951e861709fc140830a9a7716fc1374d398076045a645c497095512c61ec842a849711e425841638496058c66e8d2b08fa42fa0b1cc8b18fe322c67e8c8b02c623f604286a79aea0f9621b8d8a8773246cac441638d4e234464583b90496331c6d78d392462203443b888d1b560f9436d849b0586058c090839508d245f40e488fd1b4d058e49a8963123624bc84080e308ea4ea4135816304ce05946d0845100f607242e985e50da215bc19e82350b9236643da85390b51) (ReplayFast.packedGroup 6 0x1f949e3572d894a5142a01c6d328055bf62418400acf3143c745552d877a48729fcc5f12dd54ede12086d521454b9ea6192cca06740ec2c28eea9b6313047df8db10a1a3f82818d50f204b43343744b219642176c5924a298bce28a2810c12104cd400671190a29ff33a441718f8e9d8327243704eb78cf22c1a759c6cb27f138ce26184c51c653ab636688d30de938ce12186ba966b2a640958ad4906736d47a94095812a3adc2888eb3166a36c44194b359d5a130425f8ec11c662cd2760c507276e3ab259ad765012a1a0433e8b349d6f12fc75984c11f493ace04a850b0a4614742608db11f713ab604a84c1097e3efc2858fb29d431b3c37c4833898212fc41990310a5240b2419c5170a2240da04acea1097e3acc76080951d5a0c1c75b40959d663a8481982ff060e3b0416f900100c620cc4a28951226a475404a8409204a40043b280630e3a1c9c973888e906712fc7598ea120660c1c80883051ff220cc810952d05be486c149832d1dce05d49e39678aa5b40cc28393b78e3a1c54bad5033a0663f3a826caff09922c1a419d033209a20cc41b9066a09b40ccbac8fcea0673b0428684bf1f5140be24f952c9d8313047db4eb389823acc7db4eb7a03214248084eb38a0e1c7438a879f1d653ad623c93b69d6712fc7e7850d1f513ab675690350a1a4152756c5130a1240f2754c7612e593a8625f84c11d423aa4283871d0e2a1e6425f84c11d423ab4754883d20653aa682685190a5e14948184ea19d5a3aa475a883d1d663a8275ac4bf098240ca759c4c1097e3adc28585171d5d3ab67598eb49d43130425f8ea09d531c5438e85071d5212fc26096fd0f323b02754c7150e3a141c2608ea90a1640ba754c4bf0982141c38e87151d523ab428b87991d5d411e26084c50cb53ade75485231d6d40be29187991d6d3ad626084bf205e3ab475a85091d7540be26084bf208e1454290902ea08f130425f90350a1e411abb4c6d9091e5912255c3b109555d9e2509084aecb130c26297618de21aea6d8c5070e3a1c542608db11f6a5d6c7df4db1aec2143cbb28fcd1d221c5438e8db11f455d96283871d0e2a1e6441e883f1f295d86283871d0e2a12fc7d98fa72eb720f43cc57598a0e1c7438a87989d675d6426084bf1d6558f6293963c9d673acc75485111d553ace28e850b1d655d66292975896635d6c70597611f992a461d6829906b9292626084c515222cc4b5a8a48aec717dcbaf57618dde428abafc4c1098605142e54fad8b063eb2524c68514915d763fd85c8aeb71bcc71186ed21455d6626084bf0a56146481657578ab24c3238cc70f0e321f92baac5070e7e42eaba9c15b01155d46028815f0a5a023aba7c0530056085c1768090ae9b5b2c5504e9fa01a3a7ab99c7352e655d2e3c48785193d36d66da8f4f0c723ef26dac6370c6a3d5a688c5530e862772680cdb51a221e146804db58f0e1e246da57498a9e4c92a63c067298d150e2a181792d85269602e815d13495d1e02e923aae6700ccb995235881218c491a574593be44d4ba1c75928355d0602b8029043a0242b9fc179016d20a63b488288f8b1e9c40887c48583492c1604de5a1a6379450a573d80a6085c997573b805a44aab9cd20f0121477e398852723bd04ce02a815b02655cde6c184371ad947e68fc915aa2e705b48b9513f898244fa917d22f23bd52260269488ae6b009c0b0808eae671614269532f8a4e4cba17bc069007e0bdc05957318dda4c82b97c3f326955cb6030863d09e95a5e40987a7066a1f12505c75b1415558e2349562ad03126cb4b51c385c2470a902c067007a4812819d68120663ae24a3c947262540ce8198525209d5a06b408ec30a1e4102b40c50b0a323ac2803c2e1200d556603280b0a5830c0c96054ad805652b2960c34d2ab136c62ac8db0a2b71d948ad4dd9860a37626d8c30725810a5e01c8296977736c45da85d5177536c62f185dd1b612ebe2f085e7175d2fd6009968096ff340c5fa808716fd5cae23e88b6ae531a143745727839a123c19f554788fe0a64aa357258be61bdab91c81b2e4323dc4e6567788fa237ca9f564f900e1722985c7cd2615593646a9118ac531b5c33786e4ac4f11cc127526380de38da809d62724c5403680985270a364032405c487101553e636d94f8abb71b24b2651c580ae4712a3cc02b28f14636120918c9b6f123c6db551d82e659daa86c3272a390fc601a83f0a8d311cca34414d829a593a402c8052bb551ae0158f70a53751ac94d43cd85d60f329c5c6d52a19134625b84d0a6ff58a49bf52a988fe4e2a09bc06d026d38ae03692a8941f12dc507471b8e3638aab8fd1b70ac21a62b7dc64f2df55c76756851f1d815c6e23a8250ae3319e46245717aa1e347296dc1b125b55c5629c8690ad4304acb50559582565652413c83d104e173ab7dc0750a095aee008800702295916b6086e6a02b0a1423483d72c89341636086bf1a09404e809850f2029591eb5d84e09d4f1cac19196469d433ab4b7d8ec09d3f3a9c74f850d1d415c4e3878504ae2311d4127570f890622f2931d0f124c65002b86d1f30ba15c2e00c800b02315c262c28ed6ae0f063c0df56ff84fe5bfab82c6d5117956aead590f6adef01bcb7b516188ee4582b81c4f90ef95c06293903495a7090c56956f9ab020972826d6f9207a))))) (q (q (q (ReplayFast.packedGroup 6 0x5dbc50d8af70e4717dc3914b2585da46ba56ac49f11992b2e2499308958f12644674a9f9f1a3fac1b48f049533041c1ac4a93839a5da253ed4430dc529e649889c92e5129d623a965c94a33fe47bd418983122722525cedf1eee0cd47f14a2da7fa02e250dc8d51435289600b800f2d21286e00b91109277235488847278d0a1b92391c017293918ee00b84c109864e9431d86f30b9118ee00b93a50982130c80086ed0b91005e3fd801686df413457b424ba04a51a200bc24b162a005c1b793ed15fe176c58e44c58b0215fc76e436f802e092c1b785d30da212fc26185ab0982428c31d919086df2c545258a248497005c2e99408812b2204a38401784960dbc00b86cd14ea118445d401786de4fb400b80950cca2c549db8aaf0dd2272449884c3097e298c26284750d8628b4128424b86de4fb400b80950cca092c37793b70da22c5437489c9126213165318aaf2a1e2bfa125d0a31c2a092c58e8aaf0f7e2bfa125c24104962a2457b436fa7da025433287e70f6a0dbc4698b1516462c721b7c01706de4002226c5ed28110dbe39187150da21f92125c00f098612fc00e85a90b62180c08a4017a76e092c00b8f948497005c226871d0e2a130426183ad07621e6c2e5816f2f3e412457b40179c1a2c54226893b012a19943f3871d0e2a1304262801702f20eb41d8839b0b7e1e6c83c979f15ee1ba4bce89c7139a22fc84088f70d222074331974b03925e6a00bc36f089a17dc7068b150e3a1c543cc844d012a19942608017098a092c37489c721022034bce86910d3222fc3318deb039208a4877979b1d320c4453c424b91aa092a226c0951662203449d80950fce29443938a23162a199437489c91262271c4b386c3158e2c8c3da8a1b14ce11341b8812102565e12533c4c3097e53441288aff145b03448624a1b88921244a688a85145a2bfa393c7e7012a24ec58a86650e4e1ba44e688f729fe42bc50d47278fce025449d880d14a2003c00e87271462235408b8acb01ca3bac30685551de21e1c77483ab153d1c9e24c87e7012a24ec52886650e4e23544658a6729521a6434986511a7629f41d5901c94fb1c7438a84c1002e003c25f8a9294cf2c543618cf314ce1ba4a5f89cc94cf5a8453c4a5194c628c446a8a67003a003c08b8b150cca12fc3748b23139a1ed481988f72e56183440e85570aaa1e1cb458a510756542a53ac6cd214528c646a81629277383449d8a751462003c00e8a7d177638cc3688117165a039476b4a7d901a29d4518800f003a16fc53e85eb022e2cb40729079166a3b1a53ec71d0e2a130425f860d164a1e643689477214524ee7068b1514ea0254332880d15aa411c2df85f7162a1b0c04a866520f22a6436c893b162a2b5436c849104d207245928095098213146d888bf14f9411e53a86c30982130c2e5975f0242451454c4e0d96620252594cfa72e123f12591d7230dd12c860548180959b50bca164abf832e03441264a938f365502546c1a12bb52a2638e8715098212fc3cc947694fb198c3484a4988ea51ba514d0a904d528965148a310bba2cb204ac71d0e2a0254512879914921b448514a25812a17ac5124a499c4622fc8964a25812a28945248fc0944b1c7438a84c1097e174c512855f0aba1e6c0558a4baec628b63688e32944b174c9d28b150982130c25f8a250b961b442d590a30c7705b46ff4095a74a2c5404a863b1642174c9d28b150e3a1c5426084bf0abe15743cd80ab2ec628a4b52463b8c7628b42df8a49a74a2c5404a84c1097e19bc7e688bf208e292c59197a10abd28b631d93a5162a025483c8a2d151219bc33c8a48947303947724a2d901a4e9458a8b290c7641e451c84c30982172c04a86d9092229f437389c7210209ac095866f145929f64069079147212449d28b150db21304262865d0392591251cd3a5162a13042628a7d0cde1a145668a391bd6197455f81c92ed118ee9d28b15165220343f384c1097e3f047068fb71f5238442df90791dfa1ba47ec89c7117e42048238fd70c7629f4566863d11aa5e6a31dd3a5162a1ba44e688f7138e4204bd18a99151a2a4c36b863b134e15ec40d57a3a74a2c5404a86d9092204ac134863d145b2c8c2fb8a2c966b2cd451857a18e3a1c5426084bf0aba02b43cd579f898212fc2fb8560af3b36c47e685f715ed28a62ed8a28af371b641348491158d5e662868fc2af2f1a7488557638ba62eeab52cb2d0bba5d8c5184db1897e36c47d951458db21244b5286e29777130400b84c3003a45142e44a25944a28c42f18b24944b179c2f08a24975f2eec2ed8baea093130425f904910461434bcac51b1d55412626084bf205a58f48245793933e2732bb7c5072edd1ffe25187feaf2323449d9578fad9227229dac8d127695e3624388ba9bd7130426281f31bd55e2e3498fd8aebb17f4bae57898982005c261801d0ff6174435095c502ad5e1e3618a00af0b41e454257838fae4f1a49dc93b0dc55d7626084c32eb95e0688b977f92765ca2a76c49129d9292e342866f14955d66a6d93852eb15df636390a190de4282bbdc6d509124f1ca9f9774aef3121c3ec88b6a6fb121c9be577791a2058abbac7d92a055dce9619771936618aabb7c69901295db63da85b0aed723540a74b15a7da2c52bb2c8d50171539e3ec94e6aeb71b4c0848260aeb3) (ReplayFast.packedGroup 6 0x2bb63f18afa95a30a045688aed1672220454f4f21aa72129e09590a881031c7c253845b0e2e0a04141827f075a02041b0817315421e6c7494f119fc63f1c40b8fda9b970a0413f8f8b1eee0b947ed4081875a129c04081791b9502061d688c3094e22ac460871f0e2e1e6c7908081113e3fa2040cf1101013c86140827f1f0e3dd41708aa09e23205458c4ec9850209fc7888f211e1e3c747648f1929563c526e5caa10e3e0a0413f8dcb1d255dc62b7801f0e5243a475985a30b92191c30f4b0bac522c2abb7c28504fe11fc1fe466d8cda53cab1dd63b2a5d0ae624e82b8aec70d8441d8358aebf038c0728ab2a3131844846460b8c164622b1fc28104fe3a4a7cdd63f1fe53dae7cd8edd1ed63b4abaec6d9222d5d2e36c928094d3090c534566383b2598a7b1c8d328492b7633d93fc94d3129485a4a57894a5bba522cae70e3e1ca44478f63161528ce52b8a331489295e52b8a6915b9401e36a825a9eb719342e74435886a2b9a208cf5b08213ff6140827f200e3ff2b91c7170e5221d2b86c2df2e131c7c38b879aadff147c86152eb8e3e1c5c140800d002a09fc2ab92ea94771f8c24396fe946728cc51d553f8d9655d2519c1a9146529a60cf8a689acb0a0400a801f050a08146b28208a1ff43fcb864a578342068c52b4a65801a006c9cb953f0231294e52980e714c95bee006801b022a058c09a56f99fae18f47a9443388662b9a21acad9086a28faa73c39d29cd5bbe1208283050a122423756d9893e42d2b60c28104fe3b3c1708ed09f373e6c7b5c3351ed55af66fb83351c295ade14082852db11f263e488cd08b6119445d86b10f655a9644488c6ad231ff4467568b85864422778c3911de20e2a983c011000e045a470c4f7260d12be24b847d11c212bab31c6692cc510061e98400ad031f8ca9156538b121aa4314530b864e4c2ab28c5f1229959160e78671067d58ae0a28270ac1b12840a1826ea9631774a58467d8cfa1324362862eabc741fc6c652818cf24ff283fc8d52c1912560e79280873f12541cf907eabc3510c0b355a98ce21b92ac0d45d119555d62f686faaacf1b5c9fe55658dae27249fe555b90de18aaaa2c889110a1caaaa0c67129e554e636c959487f7125c1fd4b318cce184437192410c55130618f8b3107360e2c85984c106b154ae2df811ea9ff236c24c88caa1cf203487345878992161aa64c0d1126d52febb8824ea97b234ca57c483117152b636688cb28ba2332846c6c703525dca335c1cf0cd5401640388010e553d76290898086ab00ac1718055211a0afa1a4c34906aa11ba7adc413081e4012208cf5d08223d6aa4ed4af252d51d6051809f004551be016852100aa51d2a32c0c50086003a98fc525263d51763b888bb0f56071aa2dc7ab0ee61caaa1cc051004e5d4aa17cfcb1e0a057c74753fd8d7e1b929dbc4d9021e16aa9d4c6110dae1902302c6cb0c0a1bea9ccc1e503de04129c5c6d92d821b8a9bfc5751002173299fc739096e486c14a886b20f94bbe39887571022161486152d99fee223a843c0471c5a139c3a688bc801f003c84352c7801e5a02962c00f2df14ae600795449d4f003c753529d801e5bba80ac00f20294a6e00795a8a4bb003cb5e5237801e5ada90bc00f2acd474600795809a13003c68441f5801e07d28d7c00f25b1468e007925ca303003c9d44d0d801e34328b9c00f230107ee00781faa2af003cb2847f5801e1fd28a2c00f2c5544de00795e0a25b003cab250a3801e594a826c00f246d054600781508293003c0a45049801e578a823c00f253940ce0079574a03b003ca955001801e556a7fcc00f26fd3bc600791569dd7003c96247cb801e1f2a774c00f27151c6e007871a9d6f003ca324e33801e5172715c00f28b50956007825481ef003c07b4e0d801e4e626f6c00f253504de00781369bd7003c7154dd7801e375a2c8c00f0b21071e00781c68e57003c3954023801e008a6d8c52101852eee029821701152cb63ad805505da00ac59682bf177610f40484bbb8e664ae44804b2d80aa1ccc176802b12a6256487e8905052a110c0484b1d86a645ca1e6c055079a299a58ac15f22952c1e02492c68ea30bd43a845438602150a57fd4bd267d2bde03482fb24412abe0c58225007a4932544c2f3238928161118a0485ff01a417f9220930347044c09734950b0bec9774a6780aa52b2531c6f30d31282e1b4805b1415290e89b913082eb05d4b174a258ef65bea511c1a10499286e2d794c9224d2676234845f07f91c8e05e92168e3b0a2419d4105801e03e40824715801e04048e8463b97d6110c67444559c5a115445e44c3ade254e2260c00f0e96455a25fc00b2345008631e8fb6801f0084391800e86df050ca29402194362bdc007975d163a1e1438e87150f3212fc5448fab21461b441b74017935e2672007d3b7143618ec58a8eb71436288c31d8b1514c65e2458e85e70dd22724498944d155e003c36180170982130c5128a8514861f8c0108a669487286c0078a230c762c545128a8514c65e2458e85e70dd2272449886c3002e13042618aff29a2008622494392875003e0078a1b276e298a00ec87728e1003e1248021001e06fc50d8b2d003a290c5838a23034237b485186d1022e2bfc0728ec8966b179c3744b31863e0e6c1c84b2d965a18ec58a4b2d8dba)) (q (ReplayFast.packedGroup 6 0x3f5a906c981164a3b8c8c0d4651e4944ce03680711b6944a62449704a23700b491750ab8a4a4d1a851c00b000e08224aac1870826084c0f044c18ed21d14181922682670da4099895526990e2ea3490cd2a810b3e24d831f07160b3c24384c101ee0914a8b44c1890e126c18f8dff221a1302819c66727513ff636993b69fd3123cb314a238d8e288a7f1c1a92ef93f6e12196009f770bccb9e47c58e5e1f127d7c51f2c793e6e2319562886710cc5504f8b8db2446a3e4c8d10f913dde01e94c69e23128cb4842ff8ab60bfa783c3072ead3c0e2899746852f1cf414b4edf88ca40ca63ad5e318e93b6e3e8952887d311c41f442b784f60ada768d6332ae1134601b84d09d4f09149a44e8da996591a737c4812589386e3fa8ea687ab11ac1ea4d1786f6345a70cc49f230115c639f85709b970bb47374ceb890e33aa68dc49f21451c6e394871a95db438c985954495cf15bc2f885cc95b355144654abd88fa126454cc8d52b0224ea53dc48921621f8c089956126721fe2537d53b278d292e918880d261640724b8c8d32959256e14182850b071264237433383925332197c485153105c61408f8f04fe3dec1b48fa31e0e0ed41dd816f02da05c47488ee51f9a0b8c02a94a315363f8419a88351fcd045646588c70fce02fe05f88c3118a127c25682811f362b9a05fc0bf05be5c246e540bf91ba0c2c7f68081017e3a340b98edf02f23f1c197816f1e0602f413f8f7714f604542c1833312b5160e0188aec86ff09fc5258abd15360c1c788432f8e4a1c5c1bf40bf9fda09fc7bb8a7b11ba0c2c0408a6f022a116c392871f0e2e003400d82e3017e25c446e830b1fda020425680d121822ab44ad847514bd02fe13f8f7700560c2c53782e31fda29ec46e8081022a1c9438b8f0302e205b47e38edf065e02fc1bfc5790b061f947f1432f86163c0c1bf8ad912ce12b42458371158502fe19780bf15db44a489849719dbe05dc7e389710fca04747f186d5280e22f4a4b8faf0afe51ba4b8c1771f8e00ac1718a7b0af21b444b8946f117a3f8c7d78aed1fb63c442969751246651f2576d31723c2141c8ee8fba94f71cdc39d8fe311563fa24adcfed04fe3ddc256845b14f6256a4b8c57902e6169c7468faf05c651ba4adc8dd06163fb404084ad155a2c6456c8e1b1c3209fc7bb8a6f022a122c22d871f1fc6292c3de87bf066205dc0b98afb12e23f1c7888e8d0da20b8ca3788bd1f5e4c5c2a791e11fa63eec205895a95b323747f6808104fe3ddc256845b125e2c645568ad90f7e0cd457d94db14be5c6c3638b0295b309fc7bb8fed1fc629ee4558fe9050a09fc1f783ff15b129be1408f8f11863e2a101c015003e13dcaa686b50cc6467c346820294af1cf4a37430b94ae12b4550830b11b929a634786fc94af09fc14082df2e1244ca185c71f0e2e0c2cb6580ab0f31287e46e87250e2e5d6246ec115143e12b623e849911aa388c85a4115822a5bbc24f84ad2e464fb457388dd16220454a0e8a3f2d362c0c35f8a572e4e2a02256c11509121b540ac801b117a29a4256977494d3045446e93ed1622430406896ef1632179c25284a31ff9294e8558f8c87472344af6413589125a1208ac11504ea0e8c9f68135050609fc52f8a8116321b642f39449155a121c52980d101ca2bb41b04a53a7da0e8c36c81351632179c52f9449155a1b0c37389c9126209441268473032e5dbc56c411587464fb409a81151586297c5408b1914771b0c300c6d92a72179c47d4115822a4fb452f411582b24fb409a800d003629a424383c5022a3b4c0718aac874723749f68b10826b4fb40ac800d04fe006c09a8601022a29bc5298ed3074628ea53bc4a308dd29be09a827f0c020564006801b022a534a51dc159001a006c08a96c11541180624394e6826b056409a88d12df504d609a959d14f604d49f688dd29a6294c5568afb1da6180453785dd1dae210ca6b46018d9228042ee8b10826b0564300813514f628eca698a529477056430081351a364fb47638a8102562b0a09ac00d0036045409a83af147518060ac800d0036180408a9777026918060ac8d1b27da003400a8a7714f60efc52995532bba18040594a7b850609fc24387d906c129de0ac8d1b050209fc7688ec71d9e483413f8ecf1a363b1c1408ed114f629dc1b482e51da63b7c4158edaa41b04ac1708a9ca1530a0413f8ecf1da23b1c76d8edf06d20b9454e50a581ca3c82845c6b50b82196a7fecac31e422a02575c9311392541a551c47329a110ce2198ad894cb0a1413f920c946f1a24b9248dd91a628dc244815914ca23748604a65946e5bbc2518a651546429451b4aa3946e1264b774a65817228dc2448159284a299446e86cd154628fc581867f02b23ff4813974d25d61bea551c7170e52503443a4a65a18228da529d75f14a5296e2418ad2946f234c36686f9146e1a2caba871f14ca1ca455182292d6e223c1408f9b14b628e45754aa384fe0a0438f93bf0e2e1b3437d85f30f323a4c1878aa715461e147f04a378e3e4efc38b86cd0df617cc3cc8159001a005405896e304fe0a040ac800d002a02c438f87170f323a4c5538aa3146e1e140438e8a94cb0564006801b022a045c3f18a3b0e2e003400a801f0e5215bc75985ed2dd6139434485390c3e52742cc48dd91ba299259cc1212115) (q (ReplayFast.packedGroup 6 0x3d5c2d28f0500da0f32045c73b005651e41f782ed2675000603a82bd0002525c7f7808b0a9604ca045c0011f960bac9998f78800309cc7c6859d1f7a0af4283807b05ba3f2c045806f00e63c14a178f571e06452400042eb84e63e342ce8fbd0eb20bc401585a51e0a01bc04542dd8b36167c15e854b04e63e3403d80750096022c0098073046a280c0df427385d60af42838075165a3e847bc82dd04e63b8c1a69461268d0b7603a88ff12a247d444f8f571fde062ca4b946120f65222139c02700aa141cb9a947b1f96152c7eb408b9f420bcc2ce8fbd0eb20a0415e850700ea387c0458feb0eea0df485b82f51ef2228c0158fd70a963f2c2d28f050c0e05640b08ee328ca09cc16e91748c0f00aca39408b8b3a3ef49138057057a152c7e591bd261e1cbc045459d857a14e491342bd80ea4c6c9a34133913a3f5a03ac0751fbe167409982ef057904ce03a8fdf268e16740998fbd0c0e01d47ef8f25236a3a3c992851b2e8252e47bc459d82663ef430380751fbe3c9428385511d1e0bcc02b859c8267181c29c8133057b4c947bc41338c0e01d47ef813326923a3a099c75100ea3f7c0998f8d057a2cb2099cf25043a01ec03a8fdf224225344828945124a0bbc30385391f42387c9938a151eae18c43238053030e5d3c9c381e102660564a1784090b7616d4b9890d321ba526c87c47518c0e3e8403a8fdf1e4a387c3ac875b0eae3ef47c68feb0a721d449938a1524da0df47bc8f570c623a3c86e912100a608440c384091ca120a67f286ff91563fca15ec50700ea3f7c17282b300aa146c2968fbd1f9620a402385bb1dc623944a289510dfe0af2472c607052648ba414cde71fca20a419a92b11dc520a603a8fdf05ca3c9401a82b3138a25144a882bd0b761bfe2de8a9e8c0f01d49138fde8b3b2394ba04355a2ba3e32099c52d0b7a3f2a045c59d1dc501d67d083550e863c9403a854f0266022c74792d324c1022e792835500ea04cc7e58f050116181c93293008c0f1d0c97d408b82be00a402882df06060bf47bc8f8d256a0fb4045890103ba43f47ab8295234e1bfc7de85a58a2a2c52099c54f1e0a27d4771802f1e0e3a3c95a813305be0c0c17e8f7907da44ca099c9f51dc621043a192531052479c3b78feb1f7a3e34173813280eb0d5478287431e4a3f5c03a8e8f25a601042a9830724f627747de8feb097201743ae85a513ea181c0bc8ee31f1a02cc01780bd04f6019c7ab8db5030e4aea2d2d2d30e86154c93040759fae0d547828f2500f60144014821f00ea2fb416f830305fa08dc7bc83ed22663f2ca17852b011a0b8c4808fbd21fa14ec14a8b450e6e16940be51339f1a3c1402889f51dc65d4c48088ff21fa2544147829505260cb437f8fe5057a522c54f4bed9e0a1d0c5f6884113ea153441491e71dc63fac7de851925e52fb6782807b1f9650bc29582e31f7a479c41f8ff285c7014404688ff226a45749788f8d23963faa03acf251fae087c01483551e0a014403d800705c63d5c03a80731f7a3e3428c876517da44cca179162a2671d0c4fa854d10523b8c9798fea97db1464014805105be0c0c91c8b151ef224047e590fd13ea46ec9648ee3066a3f92171cf251fae087c01483551e0a014403d81c9045e0b8c16f82fd1f1a0774a1c808b1dc627d4a1742e380f63f5c4948f7922663e3403c82e30eda14ec5f692530a563f2a899cf0500a201ec3b7807724a63ef46da942f0a324852494c07b1fae3c149608ee302b6473c03c86611b6a1dbc5a5925302f90d56792835500ca01c40378e8f1f7a3e3401489291ef23e849348fd722661464a3d914922b549a6181854f22a749a47f9435586aa3de48a997491fad454e70f83551ef2473c7de931d1f1a3c948a98e8f00521464981947aa39f14ec99251538aa64c921aacf2506aa3e34882d1ed1f4116767168fe486ab0d547de85bd079a3f2a1aacfa111523a3c171803504f21d0c70f84b90eca0f347e589f50a9a3b8c2df8feb043a473c28c8fd70b3a3f9439b833505261e9c1aa894513aa103c4288f570b72137c8a991048b3b15342ce8f80a39f0b8c8e749299f4222a474782e300561d0c003806d00e23d5c7de8e4d26863f5a1e6cfa1079a3f7c4548e8f05c64ea428385150a563ef47eb8a130b8e474c32786311fd63c944948f56a7530f347ef8fa111523a3c95a82e300560154048890111fe43f49898fef27523c9498d853b25d54ea61e68fdf1f4222a4747802b00aa0b8c95a809111fe240487e83ed052a1cdc7f2883523c24bae9418fbca56b088c10e8fd723a63c92454c06502de0c1c95a43cd9f420f3477180c502da22a47f2881728de3a3c975852927514bae0328fa102da011c172875b0e661e2c4f089df21fa25449418fbd0a7a02c489092e525d551be2968b2c879b048470e8e21276e3a3c02a852d02c2528c1e653b791464ea67eb9349a36a4d1e44f8feea5d73c941128f56a5c348d47f552c58b8e3c122d2c5a51fc948d62dd8fcaa46716ec7f5522fa8fe3f9215fc76500c62abc4a9898b057e48d48ad50d18eae205416f851f2452278486a87312dfe4c540168f791d1e1f161808fa087f30bcc74743f5a4da3fac17d82ef1ef200fc9f28fe5244e15442ab8fb11f9615fc44f8fef26724b841fc83f51e4a59d401b832d225643443e252279146) (ReplayFast.packedGroup 6 0xd9c308897910a903ce7c68feb153e4c12078c0011f624c542bc80751f1a3e8402a802d130236c47718fe50086484c58e8feb25fe3c12061c0751f1a01540008fb1015e2c9479282e7005a01eca3d974f0122023c7eb8f57041e062c8d38fbd01863f2ca17920d001a359492686311316456a061c0751f1a3e840008fb10e7a21042aa92cb052a4c4c1f08fef28aa4c5a057c0751f1a3e84173805500023ec401685070a1e14942908fbd1fae3f2c3b691a70b7a21047ab9317081e3fbc989894512a20aec2dd8a9e80eb01d417e8fa0811b143cba0407580023ec403a8f25015e3a3c078808d1ef23e848f688411e0a01444918b24811b3e8404680af1d1e47b49608f0502b63b8a046c0f1018602bc74780011f6201d479280370ede3e848f688411e0a0144046890121fa03cc9a28f7881e70bb45ab408d9082248c04640f19f4201d479280011f6202bc7478fcb0a4203cc6e58f79018600dc8f692c11e0a3b8c02880bd0b02023448090d51216134c078870509a103ce882942e818702bc7478075043a3c92057c0011f6201d479280371c3e4b5c0348f791c6e0d940578ee3220a3c1405e80b51f9616040ae8fa124da3fac06180f3066a3f94a4f85070a921c8c7de40c38b021cf4487890d13de260cb4b91c11fca141ca4f40b59e0e3e82057c0011f62387c96b8f790e7a01a471b876f2c12126c20480751e4a00ec06180b523da42541c1816b1ff2252c93880af1f7a141c2ad81e51fae3d5c030822281871564a5940b59e0a00ec0348e370ede582424d80751f96030c05a8fbd0a92547493a8dec816b3d5c02c80011f62387c96b8f790e7a1dbcb04840900d201d479284e90a12088c7eb855b02c202d2111cdb5141d058603a8f250ede08c40b0855b23523fba061c03b00023ec470f92d71ef21cf43b7960900d201d479293511f7a142411182291fae030c4764223a4b23e820b0c0011f62142493f80c392fe44d47d09147011749b47f540758ede0a0403a863101163a3c17f80692c1200f49338fd71c6e126c6da82251eee4d5409b908481170af47e580011f62387c03d802d0a42022c7ab805301863de4583933900de3fbc10b942f0e72023448090d509a615fc2c08fe523f63b8a061c08b1eae0af47e580011f62148401682dd2e9e05847f7408b857a3f2c3b782811c3e062c0399583160e0d9412a8f7901163ef48d38fd70446030c0008fb10a4200b4028815f1eba024477188ff0086244490f80228117387c0398b071ef21dbcac18255031600047d882bd1f961484016807b050213a402b8f5d241a3b8c782942f0086022c047855f1202089c92642bd80ea1dbc0008fb105ae3a3c13985550a823f5c7de8db500ae560c12a90ab1fde1d0415e879a85bb5d3c176894685af01d431882ff0ab2499c7eb92051b690af641e8ff281173f2c0af812100023ec4290807b05b901d63b780011f6201d4747808b220a3c1415e8fcb285e148416b825505bb2dec0c083a9293e0df46818fe510263faa16bc0011f621484028802d25ee560c7de8f57042e485215ec08b05790b06a5d8fa0857b4c347d04273a2a63e82045c0751d1e387c283808b1f7a15142a0807725ee3f5c58382551ef244140008fb1130a3fbc7478fcb285e4c7c0b0c90121aa36c4414408b8a0e00047d880751d1e00b43b784e900ae022c9318e372b060b5c7828f57289e085c0b0942f242905862aa82350cc2301c5f2812b0bee2d2a045d10500ea3a3c12a850702c2022a12ace1f05da3de47d0804925aa0dd41bc83f32131058603a8e8f00ae141c0008fb10aaa3f5c277898b1326435448391d928f23fbc99c8f7881173a3c02b80011f6200b4a17920f011d01d61408069007a38dc1b28075240a062c7bb85070a92008c0ac81391f7a02ec782805d23fe13ba03ac0691c6e1dbcb04849b1c3e4b5c7bc8f5725be10ac03a85070ab215247e58fbd00c2022a061d1051e09022e0008fb109de262c86a80c31fca27647d04075807a0a04034876f2c120f6401184691c6e126c70f927104aa4eba000c0011d1e05847ef807523c63e3203ac07502c23f7c8e98fd700023a3c2a9808b1f7a0acc031876504e648147ab8db51f4222a46888a9f09ea264c20782c084e705847ef8001047b3a3c1838fa082c300049db8e8e8117000474792d30a7a0af47ef400180023f7c0458f7902c2473c7de416180ea00047ef808b1ef2387c02582731eae4be47c682e700aa09ec8e98fd7044609fc0cb8e1d1c4212e428c82dd1e0a51940078ee30176009c48f88e9140a4d5c48088ff0c66242c4a891d5081a102c11e9325266615342bc8fcb02c203c40798475062e116216ec08b1ef200047ef8e1f00ea012c1398f5725f23e343b291d31fae146417389ff1fd61da47d083032582494c7718fcb004e1692139c07500023f7c8e98fd701163de4111807b1c3e072411a82731f7a27f47c68b0705f201bc4948fa084e701d40008fdf23a63f5c29d931b026722847f7408b80ea00047ef87430096022c98c8fbc81170bb403a80011fbe474c7eb851900ae13a4015808b1eae36d410c9738811704cc7c6807500023f7c8e98fd70a3200ac03d80730446022c7f7931b0a9a4414782942f05c63e82099c07500023f7c3a1804b02663f2c2a684e4826700ac03a80011fbe474c7eb8e4d0eca)))) (q (q (ReplayFast.packedGroup 6 0x1d47ef808d1f7a387c7f980f31f1a28542dd85b51fd620447f288ab1fde22bc44e816081e700cc747805300ea3f7c0008fb1005a43543c3808d1f7a477c159805502ba3f5c33f80f282bb00cc7478055056601d47ef80011f6200b47f98787011a3ef43798699041e03ce2de85bb01224554079408d9f4201d47ef875900023ec40198e8f005a014c86a8e270af22a2444f82f31fae5d147f78ff32452203c4558fe52e763f2c3799733011a1832099c0751fbe00047d8832d069e3de4178921a811b05dc771405380663a3c03a8fdf05e601d47ef9227120200047d880331d1e00b47f9808d041e024402a805300ae3e347ab8a251f7902d603a8fdf06ca0df42d98f8c811b278448080011f6201d47ef8731011a1e2c3ac87571f7a04cc7f5408d920201d47ef8781016a3ef40998feb102a0232099c0011f6200cc747802d00ea3f7c2e38f052ea248d205ac98b00023ec4019941b1d1d00ce0198fa0811b298c7e5403380ea3f7c91380011f6201d47ef808d1f1a49b47f5816b2a3a3b8c01992ef1fca02d47de815d1ef20bec03492211e4a491c099416b80ea3f7c0b582ef1ef105ae05a8fbd011a3e347d0815d85ee00fc03a8fdf00023ec4936951d13ce05e47f58ee31e0a3f2c40a89a4816b3e840468f8d142a01a414080011f6201d47ef82fb2a3a434c97b814d01e23f5c0ae8f2512fa261c479816b007e02d20b5c06905022a1401181f307b24ffa0aec03d240a008c0c7865e81e3547417d92f7029a0de486984090ef60d8c7828a150c6201a414080751fbe2bdc3278f251eae061c02c8de504260f640f08023124e00fc87e80b5a2423de2046c0751fbe0ba40468f79016a3f949f28fa0816b02347bc80751fbe1d6c0008fb10e6202d43c589e121aa5ccc77180f11f7a1f14b6181731f4103c60008fb100ea3f7c3ad8731250a02d60468f79007e01d47ef80011f62205c7d08fcb0602150c0bc973f1f7a02cc05a90d52e663b8c1a6967b2d764acc15440b580c6262c91d408d80ea3f7c3ad80011f620b940468fbd016a278491480f11fca205c40892e081e303c4099c6ff1fdd03c603a889f1fbd02d60468fbd00d63e840008fb1007201d47ef82e50e62387c86a90fd1c4e52344e282950af20cb405a89df12a203c40998fe50e3214140ae8fcb23ee3b8c01d81730232046c064940704ae228c0b0d3211fad057615985bb0b7a3c1402d80f2826703c403a8fdf05ca00047d88731007243f414a89c521aa52347138fa10eb609ec03d84b7225641f42c287bf267e3f2c30983cf10aa05e448e8169176903c603a8fdf05ca00047d8803921fa271419690d51c4e3e84078880f1f4201d47ef82e50eb600047d88731104a20ec7f58fcb2956282c77191ab1e0903c62bc80751fbe00047d88fe5225616147e58ee302f2210c9e3811a816b0f84196857900ea3f7c3ad80011f6248a440787bf10de02d2061c0011f6200e403a8fdf05ca1d6c398898b1322435487e89e31c4e52344e28295245215e419687bf07c221bc40780b59fca4d047f740af8e421f92046c0011f6200e403a8fdf05ca1cc4046898b132643f49258295086e4752046c0751fbe018c91d4075815e3c9405a8f790186023474780751f1a00047d882e102ba3f5c07885491f7a470c15f8f5681e302d47bc80751f1a0b840578f25018603c40468e8f240a04ca0aec0b51ef201d47c682e1011a3a3c0578f25007a030c078855b235a04ce6788f56815f01d47c680b51ef2030c078808d1d1e00047d882e116ae4b444a28fd7226a156c057815a816b023474780b51fae4ba47ab855b26a6030c07880751f1a10b42078fa10f420ecc6c140b5816a04cc79240b5811a3a3c0ae80b51f9505760468e8f01e24b747de80c300ea3e340008fb122ba262c86a928b0afe16047f28dd91dc504ce07893390265030e06180f1811a08f2061c50704e502be0008fb1007201d47c682e1011a3a3c035876d234e48848d48f571e4a3fbc10981870c4a06b2049c8ab1fdd023603a8f8d00aa00047d8802d05ce024c0468959120a2644a3d80911fae085c7ab91a702b5024e0498f7900023ec4283850f0a423ef47e5876d0581023603a8f8d05ce01540008fb1005a02344bf8987120e51ec0488fd7042e3d5c8d392ea811b02347de80931ef201d47c682e700aa00047d8802d00f602bc78280f30b763f2ca17808f01863d5c4ed81dd09a63e84792857f0606374c7f240c380ea3e3402a82e700023ec4057808d1f7a03cc0498f79234e3f5c8ec8fef01863c9457f928b0e6a15e47f28fa1069e484a061d33906063e82057c08d1f7a024c7bc80751f1a0b9c0008fb10b7a171c7e58feb0ebe4b947d08f5706064b048d38ee31fae1604b99928b1fca374c792408d81263de413f80751f1a0b9c02a80011f6200b44e7934d23aa3d5c1b28409015e264c483947b011a02440478fd71e4a083c0ac80490316030c0a895188187024c7bc80751f1a0b9c02a807b285e03cc2aa84c11f4102be03a8354812701d47c682e700aa00047d8802d0e7a02bc5928f250186240447f90d521fa44d490d829526260cb41f183eb01e23f2c04985bd02b745747de40939fde1d0419680011f624c542bc948d226a254403a8f8d0e7a09ec25b8e1d1c423c1407980931fca0cc43dc85bb1f7a1d949a6915b13aa) (q (ReplayFast.packedGroup 6 0x237410e8217002a05b48608256802b237410b813302e2087400a825795f62c6412b8a5e802b5bbc460871f1186122412096d911ba5a240998171037a44a410e82170782234c040828104fe43040bb830f0b9e4c5c27b8545002a08d4568969b148a28fa10bc147042d095e5568a491585087610d88dc837b237439287170fca0ec410d408182e204cc46e87250e2e12b404081bd0fca086e1d68aa0837b23740b9816f02f246440de86d1224d06f638b9140810323740b9816f02f21c5c040914d0b5a4504927408191ba05cc0b78179050609fc0408461252e52641b08de31bba5af4559408191ba04cc1418285037a020477941bd91ba05cc0b781790e2e003400f90c1043642d446185cf2282087405381bd037e299210ec4ad02e22a820dec8dd02e643040bc800d003e0c1c05381bc843723740b990c1095a05e40b881330e2e0a04006828508b6120c10e822301560c1c05384e304ae22fc10d4257801a007c0dec1bd14663b22111caa7154a1efc54d421d91ba05c4256817302de05e4099815905023b747c48f01017a46841bf88dd02de0a041428217117e0f04053821b885210d20b8c4ad11ba086c0b98171043a095a0b8c13302e2088c10d4255965213147d6422391ba05bc16f822304a9095e46e821b02de0b7c0998255842e0f02111c8dd01020a0c1428ef2843b0a0c13f84612981005600a801f0406083210dc133050209fcb868e9282e30b7c099828104fe5c247bd8fe105ca3e3a099c8dd050209fc10d821d026605cc5284133a18204cc0ee801b11ba0ed4006811d04aa0ea4111817114a9095610e8ee4844723741da83a902e22aa40778ac882e3087410d88dd050209fc7c78f7b02e20b947f6882b1fc1087609988dd0bfa0ef41da83bb075220bc41c883f24ae08740b996512152088c11ecaad14be03bc57d4223801a007c12f825b08b612045018281050a08942138432843b20fcb1f821b91a223741dd83a90ff62a740b88fec826723741de83bb154223740b7828104fe04ca10bc2810506128cb2041dd8ff650d20d6c47f1fed05ae46b919c82c31a3cb92415d8be617320adce1512b504ce749883f14a103c614d96648187086c10b8e88816b0b14ae440938da222f2046c6890ded022e210841b08dd01d603b842c80a7229c4414033830e0164471402d80b202f4475400180023ec403a8fdf005a141c286851f0a4e148c7de8fcb1d1e3f5c0198fa101e2150c529403380ea3f7c0008fb1005a149c747851f1f9614347de80331ef2150c7d04033805a141c0008fb100ea3f7c28f8fcb0a1a3ef40b585231fae149c7478033045208ac7ab8f25224225144a892e51f1a03c47d04033805a141c0008fb100ea3f7c28f8fcb0a1a3ef40b585271d1e01ac2918fd71f4203c40bc8f8d241202c4792800b224225144a892e51eae193c2de8ef4805b00047d880751fbe022c74780931f9600b448090d52e763f940ae8ff2805b01d4000808b0066024c2b08fcb1f423ec4747802d00a63f7c39897511f763c147ab80b500aa3e34140877b06f6560c04682f51fd63de43ab90d1102a16043c58ee313c2519487e91211e4902d603a80330002022c04985610ace3a3c7d88fdf1f763d5c327802d00a63f2cba88f0501225cd4107821d1dc635948c0409381163a3c01980011f6201d47ef809311fe44d4ba18fbd0a7e489a049c08b1d1e014c01980751fbe00047d880930a7e16f427b84fb1fae3c1402891b3265e3c941078219142e3d5a049c0330bee17d47d080011f62022c747802d00a601d47ef8fbd00ae1d648e2914b265e48ec107898b1326264486a90fd2496278c713922901263c1491e8ee301861f9c05a81330f7e27147bc834d07860bd47c6843d239904ce01985f70be617ac2e98fa101163a3c7f28b230266375404280f3ae16270a061c0751fbe3ef43ac805300023ec40458e8f00ae48ec4c889e32452262c87e80330bee3e847f585d110223f940998dd528ce1652049c05300ea3f7c0008fb124523fcc2df8feb10220582046c0512589022e7d0805300023ec403a8fdf0e62024c7f2808d1f96205c2bf808b0f165bfc91f89e113be009401b80391dc643544a88f251ef205cc1a684cf28c20c047f78f770c423d5c7eb91f504564adc7c6408b80ea3f7c3ad875701163e32049d3e51ef2024c7f5926d1f1a030c03a8fdf00661bfc7f7889d1fae151c0ad409380023ec49f28f790072014c01980751fbe1cc43ab809321861e2c2bc89e113be435487e91352202486c196808d1f9648fc771803b02e646acb3d81191e0a006c8a38a0b1f7a3e342a3877b05f658247eb82d90936227447683651fde3c943f78747155e1e94395885b085502360198075011a3f7a049c0751fbe00cc40a8fcb1fe6155c7eb889d012502362ab922680a73e8403a8fdf00a60ba47c64053806601d47ef83f507f100ce0198e8f00023ec403a8fdf0e6202347de80f300a605ac0d6878b13c624144518fbb1fae3fcc7ab86f32d5906b603a82f31fbd05ae03a8fdf0eae48ca029cff300023ec40198e8f005a014c86a80751fbe3f2c89581619fca0576455934681e701d47ef80011f6200cc747802d00a64354713857923be43f4398880f0f0e03cc7e58581102a44ac7d08ee31fd63f947f983530f5622ac3f28fef0e9621bc14a8f7881e7) (ReplayFast.packedGroup 6 0x2ccc3628b2a8c5f12f425d87c512e5040639c875f066a1b6c0809385047612dc55a94070bd2065c702862e866b1afc3608b2682031ce43af86db29ea1b6c11d84bd097625cc08083348f9717a47024335896e12e47028e091c22377c99985391bf2532c19a8e16820312dc25c81011c0a382499a8e108f8b12dc702475f8db608ec25484b7097a12ec5998b2b280e17a436281970c5226ac39ece0512e51ce6a05873d0e7118be25b84bd09761afc317473dacee501c0cb875f0dae12dc25e87c50d7e1cf431447c5acee12245158b370bce2354537475f89525dac517473989522c4c5108b050d7e1b5c24484b7097a12e4b428b1b0bce1b844e389c9139a26d44d688f72d2a189c43291290f6a224440f45478dae12dc25e86bf25021d7c4e488952d9d133e2678a350952293436b86310952293439c8a46827b04f4a2744cf899e073c0e4854723922a3a3dcc4b7097a12ec7248e47134d1d6e37097930b11133e3ad854714d6133c3c5c72b151d133e25c84bd0dae19044dd8943047609a422984cf0d821dee582840b164d1d6e2a384a9166517a624486d5210e401c025949709ce1d2489445478a8e12a425e84b90bd229c43ad8a4e8ebf12f425c9695219e559a3adc6d727fa271c4da86410ea307248e445e9896e12f436a84890e6a1b5c35f85e90e7b26b450647398d7e122436a84a9096e12f425d93fd0d26271c4e489ad0c52189c0cb886504c244a47168e3d1c7225ca39ac4a9152a1cae8e490c1280e0f3483c4541834615022a3c4a9097a12ec11d86db039e151c4dd89b9128609a422989750d7e1b145388b13165611ec46a96852196053c5174721896e12f425d87208e535a24510472591a6437a391c3b126bd1c8636280178b12005c314471f896e12ec07286c90b111c5e09594e28dff12340e6812b0dfd153650c8a612d0e293a267c4bd0972133a2a0c86f0a8112a62a684b72812234c2548fb28e2b502446994048e0b482c17346ffa6b2059a319c4e109be001cb89462fa5c618a2316c04100d602c22fdc8d30bf5188631090788c4b06bc16c462191a654aca04460b88ce11841b3460789460d9a2f4d3c304b916ce437908c899f133c4db86408b4b12241b3400d873600322ced5d30e8615922cdc23b097a12ec356894304d11656aa68591917e467a2bfc61b06fd154e44686608a9b17cca044549893e0d9a2a3c4bd0972073c320454388ee45622a0c62d0d3a18ba29fc347023114ee374944328b1129e253959489c70f4cb7e44d1a19a2a8a267c4bb097a2482262c43d086e3032038c0711425006e12a801a898306bc1b144ad872e4d72254c6cd290622ec45a845b09061d348b843fb88f60fea22cc4892aa910d63fd85fd076a1f64425440b893211f4368840a85cf17b48c842e185c20b9c74a42ed85da3fd2219d07b0c191086242825e8837118c85c440f8bda4912206c5e728910b3e167840d17a206a4614440d833e068c64142cf98da303c0d08d78801b0034167440b801a2a621fcc00d15790fd60068ad887d7003457643e3801a292a1e6c00d28c90ef60069474876700349cc4383801a516a1bfc00d20090dee006954486eb0034a2e4367801a25c21b1c00d0e2904160068104801f00340074355801a4b1a1a9c00d1cdd0cc60068e1a8617003494e42ff801a4a6a17cc00d24b90bae006923685d300348e842e5801a4cf2171c00d227d0b760068d0883eb00340fa42d9801a46ba16bc00d23450b160068e188583003468642bf801a45ca0fdc00d03f50af60069156857700343fa4285801a4512141c00d226d0a06006912c84ff003468d4273801a41320a8c00d02a10526006814884b7003480e4257801a574211ec00d0f95088e0068ee8843b003475b421b801a38ca10bc00d1c5503de00680f6838f00347064137801a04da0dec00d1bd505c600689d082df00342c84133801a071a08ac00d0e55008e0068022817f1b3c305400d817e003418540bf91a200347d1408f907e20d49e340818902536a02ac6c12ed1007e23388cc8037131476a4015a85a2b3483185271d7d003600a8133095a006c0b1800d21be0f02006c0150266006c368856f11ba17c400f87291c46003408a85cb0d76471c30f400d802a237400d85f102663f34368953f02e205640b7816d2ca23b9489382811f1e3a4402a802704fe3dec187800d11723fc4241931307de253456f8ae3120a1784047400d9c461c5c00688b3216a02fc98793191f7d006e00a84ad02e204cc46e821b0102003400d811d047a3b92040c489143d005625680150ade23742f881bd02da020446185cc8103005446e81bd02da15bc2f8808102e2056438b800d042e42d445896eb09ca007c39488e10c3e166210bc5790e2e0a04006827f252e37ec6fb8e0b1b8e085c52b84e51c05085e283828104fe37ec6fb8e0b1b8e299c480890321aa26a498a85e91c0638fc29d88171c2506f600a86d111ba17c404081712ca222c455083a1158606f4b7790b502fa297c12181211502124458186c711a62c44101c679287506f646e80150da2594445885f108ce122c46181bd0242051486097711502297c58886d904d61b0c84096d9118250ec4e38b0b0d02080c57941bd91862b9c46e415b8be20424afb401582e204cc46e81bd002a0edc1d884a90446056a00ac1710266))) (q (ReplayFast.packedGroup 6 0x541a029c8d126f9000e029858f0eb6000a029c58f0006014c252885a8203151ca9740038b32014c12193ed0b1e000c36b8b0d0d422c6c2678af509ee2c1441c8adb0906040457e86d10ade17ac31780930d76593c40087dd0c360452080c05327da163c08085db0dd227244cd871f0e51000e02993ed0202163c3618239097a12ec4d3859b00061a8458d40038202163c36184bd097608e44d3844f0dca27244988251138e26d49f684b9099e2bd400187b91cda14e472d4003a7da133c57a84b700061c0c25c85371c9e38d42a785510a96394c6e88e4b11221e1c4f28e59117e395229bd3ed099e2bd440784b70c4a38f429b91e11cbe399440a88911cce22fc7354625a7da163c25b84bd097214e42a28e4111225a54722864d1619166e2cc93ed096e12e47348e731cae390c46885391636133c57a459990ca04042c786c3097a12dc2cc86e5139226b431393ed16091666432805327da04042c786c3096e12f436b8b0d0d422c6c2678af5160a20e43138adb135a0af44e4862f0dd2176c57e45478b8e09c2029c05327da2a0a267c58f096e12e43c285e1099e14c2254c74306fd014e080858f0d86151c2cc8053089e12a22ccc5470202163c361845309531c1c312405380a612a42c786d902021b0c25c85990b3637d470486590e71166602986650952163c36c81010d8608e425b84bd097212ec0e4875f0d5a08c411a8197049e24bc4988973139237147028e090dce194c8a0853d0ba61d2488386d10b3245323afc0530e73226c00047078b1e23543af40538952163c36c81010d8612e431286e5067e2724498824f1c22382432686311c42000c383841312aa24b402945478b1e040436185471c4a18922a3c4b91f7e12dc7d984a909ee151a356c7390b1d151e080858f0d861b6425d84bd0472389435689391142151ca87858f114619dc3bd48a395ea102c58f48a1890e058c26f94cb0e9a22da44fc74d09bd151e2c78ab50cee2ac2254c58f0eb612a45868b050a8e163a254c58f0db20404361875b0c4a23542c7875b02021b0c25484b90f72396cb8a8e6c87eb20041fa485ba8a21ce22c7c4a91666163c59d866909522c4c46a8499166620e49ed8ae090ab189c0cb8865080120e608084bd0b6520be24f8887119d163e254882f0b1d20d630d956c8b1f163c25488cb09322c4a12bc8cd003e116c12b86bb0f5a22ea417c8d51625163e254888d15de222408084b709762ccc363882f117e20041bd843715c2120c97a821706ea2ae445b86d108ea1ed459580ef0b1e268c49c8250905f12a449d8b1290571fcc3e448298aea1f3c83a4827911a3c42317c4f70ade17ac2e44101895204043178a708c071b4c30182410ade23847fe86bb0276050430e8022904b09042f5856f11c21aec7fe861d02a1205e242810704c1204e0509331013a008a320d63b04e1040632081010cf229aa408c8d526dd1f2e3b587c50f3519063e58100857f12243209441057e401a3fac1f10fde4302111c2410daa15bc35d861d0c36122427b85010a06088ca2087ef200e43140db874710e91fbe07e810f00451f2e36a83f90ebd0dd645f83748f8b1d0439f91288f171b4c2b785eb11c23ff4aa6806d00460dfc062926a8e731a1439c475f8cf22c123adc66f0cf22cba39ec0c5045e56e401d80228e7319e45234735890a4e0a320c04b26364eac89443bb87764e3a15fce2d2251040615f8101095218be36a83f916251506446862f10d9040608086bd0d7e0fe45824101857e1b541fc810088af4a3424b90c1280e0f3434f410182020afc25e84bb08ae2b6c3208a210a822904b968a8304761b644d38453287604ac5628d33086e2ba22a0c6411442115c56d84b70e6a1b6454186a11636179c2a086e88e6b2b6c25b86e50a8327244d685408c8312dc25e84bb0e562a0c11d86d9134e502c3e545418a822c12317c5c10cc5115e24486d504821cac84b8a8314821b6431297270dca115c2298ae9138e0cfc446849f1fee0f4c4368967039210c43f382b3070a0db4562410182022c3483f82be8c4b12f425d823b0db2269a2a6c12111c1133e374899513950afe0808a6d095229c425b84bd097212ec15f8a4f04761b645308499066a23544658a6b099e25d44d7862727b621bc52c44cf9cb6193473643358d7a0fe215fca61020229b413184b9251a472415f88d914e6040453684a914e212e42a685e721ca2b1c32886591f6d0afea6f86510cb2413a080c10127da2982080c4cf09521ce40808625145e0cd42548b2b096e1904a0381b5035e17a4317823b1c722a5411382be8c5f06bc0da84a90c5e1b6c54a815120f1190636a84a9096e12ec4cc89ab0c821cd42c4858f0bbe1ed490c8b3c8c8312a425b84bd032e18a45994625899e1ce431294070dae12dc25e84b9032e06d40d783350bd22c9c31489ab136a19040e484b7097a12ec15f8a8b04761cf2312c73902021d6c36b84b709761774360862521811d6e51386c1096e12f4a038197145618a44d695648e6b12a406880e704c2121455c4721873a4952312c0d10eb50d8e0f281ef06c504062678739020217a419a87350f16501c86084c1012e065c06884b7097a12ec31489b1133e189454587210b1e174c2ed85d50f6a2a5c5438141278e13ec41385608c4b501c86080f528ce189219ac4a9066a) (q (ReplayFast.packedGroup 6 0xd3601c8033095e179c18f848718fa1b0c257956b198a1b6437389c713922734840893112360d346cf87e3216211ac224848f04a2362406883e30e9e0d82235c80d094614ec1358dff0242345c1ca434daad6331418f80e529a22a8caed816502d211246b98197024214ec873846b1bd20d341fe4033895e12e401943b98cf234d216bc07f11d100ce257803918fa00cc42e8d28806700e463e84af0066261425782430772367c25e80d101fe044416b8271024255e4a2343b9877255e437443b9895e03941dc89cc847f066c477870d10ce184c43d823e807312bc01c84b98bce36b20c8c78123e100e6019872b1b5a083c25784b91a5206441b284af198a1b541209231101a00e46cf856f0d7655e4487801321820344a2381210b9a1e06b0785eb29f500e636c86c101ce1efca8389c9139a257c4cd891b11ee0cec2c6858b02ca05a440d881f2d1a4e4c01c856b024e1e0404889f10fe1241686f8d5289731cac66286d91b5a122412084af03220c7c25184b908de367ca8389c7210214ec2478d8907b2128c1208489063e11bc918880d08f60e54139810d218114ee251846f04d60484918880d08f60e520c8ccc50db224146a940339b5612bc6d685e7006634a461181910a7631f453c944c8a77128c25785e71a52308c24486d5128e331486086d901a21a14b9494470a76271c4e6812119f6420448d9117116620346c48d9705860e5419290e12a05251e24485e718461a14b9489c912be251c4c08d7308e2128c2f380e704de511c18a81212d0648c24a3c5e72e52273422288f71392266c4af836507c2251c4c0c1551b3d251e2f386c101ce1efc3c1858d0b160cec40f881b0ad600e44fb4191895e36b42f380331a520f140c88c7d10bb038cbc3959d12b506466948d53062e12bc2f38c2313025ca44e4895f135a06446b9847104de367c36a82410ade1aec3078da510de068c9e5426f81ce1efc19e41919a5212bc2f38c232e5227342228cfb11ee27244cd86850daa09040c88d9f1ac210f46c483d30d26324480c85eb184612bc6cb80b1010e3a920c8c4a50bce1b0407387bf0b1a511c40d856902421f9c35d826f2a5e21740c9861e806736ac4cc8cc50db200cc63e86c3095e36b42f38c2303221b9c4e389c9210224c488b94691b1235cc84d86851bfe382c70783970d2e155cb1a8cfa8e731b0c3608c88806736ac2578191097226646cf8cc50d82308c86080d1128e0c7c3428739088a511c6c4803319f52666ab58190932b1f7c3e78114832306446d54991a5121a4c813419183221d7a4c0c4af2b3e256a0c8c4af032226046d584af130b36b46a98c7d147633124c1cd63192a36ec4928cd8930343040688dab128e256e6a98f21198906466d582430322256c83c497d822212f24bbc48707a64b34ad1887310e20b124adc121095e308c6d686850bce511c4ad897581a212f20c8c487078e06444b88d730886308a4b8c24305320f4c7fb899d1922585419081b3004506466d584a5048612bc395869f20f258cc090820903220d4425e878d12b7308c6cf8c7d0d0a25560729446929b5524b3382e28f071e0c3dd881e92971fa43db881a928f41ec3c64943891e09aa23dc42310be59820a4c4a108f60522496c7bf2d1924a62398250924b17748524923aa7242044e386d92961247e08d88fb1dc9247623c83ab19152466252828308f71214b3843a7874e11ec90e49118da649e40d7890f8ade243691893e10d75242e47388ec920b54e484089c712074a046d248ffab2a476ca2647459cfe1d14b0d48fb91f6039c0728c5c91f734c40718c8891e7059416b958691e31b6447d95388e8b1d14afe44d78bce36e2256c4d727890abe251831f2a460e5cab08113090a090425683610e26552c02482ae895b090424281132ac211bcb978360806704842564003800600ca016c003005923a600188e890d3000c43441a58006069215bc003056d0016001800491df000c47848e38006238a476c00312ed23ae00189d68e1b000c38648e7800623ba472c00311cd2376072884c91b353949d590e88037006c59448d7833e06846bf48b5810e4faa459c0872be122c646b93b291533ecc451c6f31f51216e04385e50dfd21360958165122e2464840899b26e2565241cc797109920562bb964a8fb3564c84d82088f73552c96c478d8bce17746dd467b8cf6357a3afd2890ebd1deeb9093928ebf1a4c7cb475b858640bc090957c8e730734b9397690bce4a3a394d5390bce5dfa38fc6852e4d1c1e252824308fa24ec46a94a9070e47bca6f4703ab1e0a0a356d36b0d9e090488994ff27b216dc9f186ba82935d9c34f81e302910b66a0383cd21810656b18909727ce06dc35780fb05ae1a7c231819505b1194e2438366895f12bc5d444bd8da242c42b787e30d762164ad6914d0e9a440c005861e895f12f45b88497095e2f0446a893b08161a845dc8bc30bb65752312c8d1287d0d261a483fe8b3724c44e492808b335de43ec92f510e20aec198878d108912f625e86d9178205bc5d444bd975212f424c88d502de33cc5be8bc114622ee475a8bc32a0e176c2c7c9cd11ee151e88887e7215d14de15183fe897b2ea483f84bd1751133e4698fa2897b2d845c5816f17821b641a08bc3096e102c5dc44bb9bae4fa225cc31f14f60e5cb4044b7af1e) (ReplayFast.packedGroup 6 0x233c41480730aaa118c3be8217061626ec4ca41fd84ba062c51584f7079a1fecafd85f503fa173c03690ec879b28ac27b825d0316202c4f183cd111a2214444865703fa43b47ec806d0f1a22fcb088829142d07f625281fd037613121e6ca2b09ee09740c586dd233e47cc357861b0f16070c2108a1f079a2fca515c80b13c6289c4688fd8944f1b7483d89ef8c1a27ba12ec6d504b928861b48f8493df2ebc7e0425d890a09724f4c6d929a9044e36981130ade286a1a9c65f06a6070a13ccf7104f20144a3588e8901727bc27f90c1101619944f4880b0cca1b744f78a27144a430408680fb20f617a427f83a30daa12141ba837b0f8a135c28195b70045202e4f78a27144a430407d907b0bd213fc405898513d3197c330861d0a060a324c2d07b09fe0e8c36a84850dba0cb4442888906ea0dec4ca872d0f8a135c27b860d175e416482b905522f21e9c3ab89e889af557c32e860d0c3a135a405c9ef2182043407d84ff0daa0904510880b0a064c842e08023119e06bc4c2480b93de13fc36e90c114420e8c83d868d175e18340688663101647a21eec61b0cc6140c01181af07ba4ffa510c3a320f627bc3468baf0dba183486080d10daa12141ba864d144113fe0f881e709fd28a63e2876f22bd289ea0e89ef8daa09044f794071386070c0c586bb0a821312512c7cf265644a24f7d69b20f60e8c4f289ee9443202c2e749ef8dd2271c8408a1f10da1cac1fb89ee943f1b5424282bd100e44a44ca837510692866a1b85d1110a22242ba8a17932a0c2a507d0c1141b0344405c121288d0fdea0381b328ce4304120831f094642641fb912910161f7c8248ff883fb07f41424a0ba2321312502c98313ca1b6437389c7210254e44ffc6791aa127f614d83c693ef351c21b8d3e93df27bca9c89f597be27c621e8cb893df300421e8d46908f00043288f5886630ebc3fd919b2d4a221411e83310f26211a4f3cfd9124a3f323f0d0950fc113162628c170886359a4f2c5e70bba368a27fc28d21810d4e33093f509fe0d4c21049ab890a06dc96d89aa93c719e43428b4893c30d84234842a8fc30f4c21847d18fc21f4408a49df82e2158a4ebc9d700452776af086e89047208c7d797952059170e0a8861d0b8619724edc7c502292766374944302d1275e6eb925a93ab143cb9b49d18bc65b4a4e7d1f30ac642fa4e2c995225126ee30d88629373170c33149b18c36467a2c7c1f10b1d26ae130828d81f60a324d4d1b70cc526961ec8ef283871214357861d0842097408681c2933301ac863498588c64ffa4c1c6791985260635f86c1199d256e34695b2924b1a3430648158baa445239cc39d063e128c3fe8f1110da22144449557047a03c4198458f83ce008a24bc68d092d135e1de8562892f008c1de941287571a345b5435381f60d4a0fec15103fa08746eb8814817302e475a803281732414019936d018200cc05c86dd120a126467984af02c6135c39c8983092e24941d5858f0dd1125e62588f118cd0eae66a86d90dce271c8409539069719e46af40b9806624149b6890529be047c3b88033092e090c23e80b9212252a4bb290fb10be4494b9540b9806602e41d5834b1a1e111461c40b9920a02e4019434b920a00cca6f834b05ba5cac20486dd10b61a4c0b183ab120a537c8fe811f095e1b7426b905f20ce18342dd90130a0e413c805878723f10d2e36e890510b61a4c25780330182256ca6f811f0ee21f9c24b824302c6135c23e888f10ae217cb95846f0f6a0d141a58b231b760394773495b823e1f9ca6f86dd02c6135c64a8c8f0cf21ba459189cd0f6a23dcb95881d10ae1e1ca548c5107562642492cce31a0e249464d494788265da2464c4910256080a2c1c99d2712100a0c6c299214e0d744559572815f540c063846f031a4d2c8948713015d0306019847d0182237c9ad86d500660304a0388df284a4324bbd80c7048211f40c68582818300cc23e88c9120a28b401986d5120a4fdca1290c9280e090423e935b031a11f4bb284990181241646a803291934e44019484d94521a6c426485d84b623223c6c013000e070a26bc4d70f1a370a1abd41f06ae44a242dd2891b7e30da3f8c6851645057655b93c4806700cc9df815c89f313e4b27415d82ba113401946ff8efe159a0aec6ff095e36b46cf85df00661fc469480e70f7e216c63e86c92a1e280449a8121133e23dc2c6856910365a343f3815c8f5b1eb42e6485b80661bfc24486069077004c28247f1890e181a0aec15d1b2d1bfe2578dad1b3e177c01986cd1aa61fc466286ff18fa1b2452488dd1a521ed4243939c8dff36b466284890a92362437f84371ae51bfe24485491b120d9c2328f6311a609046cf85df281a0af44388c230bd2231c96c885b0dfe1dac3bb8d9700f617cc2b047f19b5a354c0198d9f0d9a234ca1f8ceb18fa29246944033806636aa3c0c6c10cee1324371853baf26162a25ad2892f150d367e6883b1f4500ce019834d096a367a25cc3d31fb6514c0f5849d2dee53721a6c4af00660d3463e80e50bba234435090df12b50d3609a84af1b3e0e8c69488d10c4a33147c58904851b04340114033806636aa145c7bd051a0cea01cc28b051a242a019cdad095e179c019803918fa1b0c1a68d2901c65134a2489350d4a1b644cf8cc502aa367c235c7bf0b19)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10473b40cb8196058c065856f007e01bc0cf87e321621b44a2a932b059e044c0fc8661038a22fc0b8960f0e7a50c2089c56f09ee140c119908f022616f42d442cf848a546a119c1110b620806020804b045d067e065856f007e079c0f884870fc61b440cf81f90b1e375c07f907683f342c499594550fc6044486284dd02e221d442c865a833f15bc32a86590d76091c233858f119e04442dd914c81f715bc2e4926b06fd032e06580fb007e01bc0fc91d70c3a067a0fed1d70c361adc35a86af023e41e42528d3b0b86028c21041f989ee18c40f38fd91f7e54d4283820f05be02b4748805709de264c4838091247200940e28f26833f08d411880a30389032e07d84f7007e032c0c9c1f30aa5032e4f280fb09ee00fc36e84870326475c33086af0d6a1adc30d861d11122304af588bf0ba2568c4ca8ef306f622f4065874102e2135a0c9c48709ee00fc0f38193094648c44068889110a581c0fc8995048e1acc40283bd0b1e22f41bd84db033d064e01f81ed03e213dc0c988c12c0e22fc06681f90d72524a0fcc885111226540f681f103ce121c27b8ef32b46447c1908dd706f658441de84db117a067e3a0856283271b74037803f03da07c40f381c909ee321c8cf86af0d6e186c1ef8193033e43fc09096d52da20714375969e833f467c30d86b70d5e121c2df880711860dfc4ca8ef3117a375c3a0819e83271adc8f480cd2c16230c77940fb8dba18345d7803f090e03ec0f9886d111a201c9fa865f0c363f040008995117a4c5c44b8fc281f71b743068baf1f821a04b9b408b8c6213b4277876100c2211a01fc06f038218c426284091a6621b4a2b888d000203ec28384f7090e022c04f803f11c217ac2b787e321621b44a9282332dd6080422a88590cc5022e403832d1e2e1d84276898b131e27ac87e89c111061c2c380885110a60dfc4ca8f231e3e1d043a7874d0f863c747878f150f0e486a01fc06f190e064c33284c501f6121c27b8507111a00044368807093e515c699840903820cb401f86630c1e1abc30d837f132a1cb445e88650e821d3c3a689e12cbe47a42e985570dd227244d6919703fa07e401a808a83fb18ac78789bf1e29022e27b866323d2155c00081f909ee198c8f485570a0e00041968631226243f444c8e8b1dfe014404541f99ede3d2c7b68f75236239f2045c9011316024427782111e9d00fe643848710da201c24f94571a66080401f960b2cbe5b540de8247221a0dfc4ca955113fa0d8201fc48709ee127c4368d33007e15542ad92971cee436c1e383430f2a44341bf403f83f208040e486650dba446424384f710da201c24f94571a6600fc6eb8023048e15dc9f4910d0116172c8df92af06fe26542e98557115a586c3a9829b19325b5c9c5403f8c96446424384f70a0e2234000886d065a0bc41ed8863115622b41a981fd007e0b3a0fec0252e3e16dc8df8dc71c06384c6f48731008a07f21a9c0470aa2152c73b42f1804a121c27b8507100e0cb41bf89950e5a136c1528753115a07f4167c0a500761fe20fec6312e3e16dc8df8e071b8e384c6fb876109e60bc452141938dba131403780fb090e13dc4368807111a34cc0e0919f0cc21abc30d819304020dfc4ca88bd0e821d3c3a696430ac61574470819f00f6174c6eb836101a207f404f89e31e3507f6b4d89d8833f13dc00484db054a273c69c80a5078e0d7207dc4c5111a01bc36e886d0d32422c07d87e30da207f40cf94630cbe140c2dd85c70c3a5bac2d780470225067e36887e328ae21b469982010466067a0fec1c103f908ce8ba88fc833f07e410087e3111a21b48458807093e044c0cf81110b76431432d84dd0afd03ee36e869903822ebc3068fc101f63c620fed6ab013e3c6a0cfc1132322044473b9553016e18b417d85ad23061f42089c9d701fe008a07dc681059d027e59f8b5f1692067c5cb406f80de027c8b281f3111a1b74afd90c10daa41ec07d83530226140c330868d0c1a0f720dac31f14ed027e1d1809e82271214011828d0369027e03781130d1a0ebc0db81fd23ae1abc4d5809f0465108627b954d2ba612a42b243af822613dc037868d2e5a121412086dd03fa475c33086af0c3a57ac1d785eb0bd228941ba90c106f603ec3e284d6836b06d413043afa3ae186c27b86612bea557c462837f08de45442ce411380de1b740fe811320f618341d7888511121b5450f899513560c2c2819072875f1b74037972d20f618340db92310daa287c80389ab298a140c92441138dba10cc40596ab03fa01bc2428113175e0f7436a85e9144a0dd4860837b01f61f144c2864d0b9e108403283ae884356dc1464113822655821eed231101601bcb968baf0daa17a451290c101f604341ee83530046140c33186b523d2593cb2c80650f8a0ebe4118ba286a7090430e81af2a36198c9ff85c12b3107f627f806e83870cfc2488b8e80e71e5c1d7884f117e2122037c3a30dba01cc24290c103fa1a648db86d500de223444288890c920dd44ca882906161312037c6d50cc61ad430d861d03860a3450f9419119e553403784650aaa5c0c4ca9569061507f64058073090a07f48eb83530d5e186c0e1888906ea2654b0b830a879b1b4c412425d96462eb20fed6ab144d01ce0fe864b0ca21b748db869904ba062c4e186d521820b6450f828d0b9e) (ReplayFast.packedGroup 6 0xdec35786b1054603c45f987f9024209cc06880470ea60594a2387a1122e19944c191d721020cca021c8d100862e3c0f0972d16d2124436c800922ca2e6c5d6806f2dda2e9c33c9281038650ec4e581c9024223d411e8ba30bc21e140f890b110ca095620988a4847b1a3427b91d705e2087645f969883e31b74306829709bd0786276804316861a145d68b8f00de5bb436e8009174a176cb94855d043a271c5b490810db2070c248911704d6072427b8b9b02422234178404384aa5cb40048043216221cc11e81f10aa607820f8c68d03e107866e78009216221cc3f182bd1db6233c1a984650a0213d4b078a0d2cd1010e00482552e5a01bc31889e5190e281402185070d1a3f0427b8fb703c216fc26b41e18a0e18c477e805d051e13ba021c6dd04aa5cb40378c87140a279400491650c1a12a40fc8fa70afe1b743068009052e048402188bf110a0f72021c6dd0c1a5cb4037800103c23ed402181c904525b44743850f197d0a5e14b88bf1eb50a5e000829703c3193c0f08f508aff361c6c284c91b05095636e800904aa5a6c36e800900de279437489c713924204498821d075e54e46a88c631a9e2a3460043af998631145ef8a8d19810a5e2e7924f26fe201c15e830b106a265210ec55d0a0e41e410e91c903ee515caf78fc11f0a16f42df814b02a254bc01283af05be0a5a2aec60d0739154e2f385e31b35152e3f3951e89ff1574020856489eb11fc84e43618012128c18f806f08fe48c4699880d110a22241ef8995100a0c2c10b837b0d620a8c07895a52b560d82034c64d00d113ce1f0832d05be0a647bd829124361ccc7d9854f1fc10bc633194370d5e186c15e8807132a5c3a10ec69920f247240a58651043a0004a9782a1057a201c4008835132a04541788795078e4dca0f8d0b110e61f8c2b782bd1db60d4c28086610ba207c4b6a91752cd113b600486dd04ab42c4439823d10e21f8c12a856f057a0b0476d862f06a61404a3195190ba1139e8d2911c89bf5aac0fc44dd8646045226bcfd30eba13b4147c98b21fa0a3c14bc3c71f2d0a3e1f0832d05be0a647b9829705220a3c7d4872d004a139a254c4df0e9a3a32233c7df2e1d08f645f823c88ab1a8c94044338ff623442f780690b5a479442244218eda19821efc80d07d621cc85843dd911219344ca907322d20c2a1d7c3e1065a4724328821d1f6e0a849418f73128a0a3a1cec6991f810d4e368830a84ab42c415e88732a5e08f676d837a846707ec1f541fd911a10b20e2c6c30d7e31ea0cfc50d1f7d044e44686408177365463b92c31ad901a62b785ef0b91002605d800900d217bc2b787fb2bf607742e485010a06447c08995bb29a5044e76d8f1109460e741bd95570f264ab2034c06f017600240ab8009022602ec3328068822701bc05d80090226055e24387fb11a21f24ae288c7119a4df4bbc8fd90c9a0dec23291692c221d3cb2f9762822700243fd95fb11a21f24463977911423ecc1bd87411fc2148cb9b40cb91a2282a05dc6a1001101a63fd85f52a9a15dc35a84f720e6173c8cf955f110a22241bd806d047a1e443908156807f177447840378dba032a00dc1ed0d1a07f2004c06f007e006c01b800900d202ec03496ed033e1b9205dc6a30db22d445b285b316dd01a633c8ba6806f121c34684f7048607b425296b520f21904357861b0c3a052c444888d2bd626541de95a3117a0dec3a089de8037006c0b1825480370024b55806f2dda00fc089801b046609542b787e321621b4401b82cf28aa4c5c84794312dd603fc2e980230dd2140c4e48931038a51dc05d86bb013a01a4324842d00022e6c4a3969e84ab0024b55806f175e067c3744233adda072432881f32462070c5b2843716cd07165ae8bb125862e52089c48700125aac01f806f1c1e07e42b787e321621b4401b912310ea1d3c3a68233059e071408994310cc21cf445f85d08467079c0f8858f1bae33920fcc6dd13dd067e4e4893102e32e9c088cb5b25862e4a065cbaf2b350186bb48b9a8013018403780090ade00fc065868d0fc642c4368908f059e50c4b7581c501a203fc2e9858f0cca08b403d89d8817702ec088850d2cf104467dc85271d0902ee7d28fab0a363a0a030c009006f04442b784870fc642c436890c52bbe13741b0887508da448a00dd72d007d006608f84a51a75002601f80cb0d1a1994037832d0c621b745d7860d2e5a279c24380191f6a00242708fa7006e3d440308043111222fc44290730b9e3f1c4ca837b21ee1d747e2801b0e5a13d43d3898b13d61f1a021cf511f6a121c00092310cc63aa435786b50c3647a44c5964f132a597c86a8fc5117a3b5cb9993172f3100de34681f30452275474340099c16002c0048d33246257ac0da40098d1a0024b6a81f3045205c474389d51f4d006601f80cb0dba19943468baf00de5cb44f3860d1c16321c32786470c9a3d440009231001213840f080190242171cb2f89b910da233c76b88af091609544f48cba80331a342708fa70c9a00043278f510a06382c10786311df6010c02c8117003202ec2bb81c526423c644568187006e3f24429819e83c3102420b90dd1f05067e0f089271256239450487091105010e73b9553241202cca538f1905be1d8c7c14009adaa002473b955301420f1a004c009008634e41164171a66e)) (q (ReplayFast.packedGroup 6 0x445c68e81df1b0901560e68054851f1b642489729138e273484088f704d6445c0908d1d1b0a061c3df968d1b0506ee36c8491183e2fe436095070f7e27a44e6812111ee077c40f87e7030e1e1460e41878bee56d2052cbdf198233246518a49188a1efc36097292b3e0292044c00901121a6c3608c1f19825e046c2408993ea1b6437389c7210202246c69117184d02264fa84910db21b9c4e3908104d207244e688f7139224c44f481210dba02240c391170d0a06ec50f84c48377200463893111ace0a7c15382f1236e3f020c3c7e70242305c0c38801037622fc14f8a0a83771f9c0e48001054e105c147408993ea124436c86e7138e420413481c9139623d44e68997139224c44f48121052e445c34281bb18e24c446b382ff286e13a427b90dd1b0658b43c283ad0a66022467742ff911222144ca8d871446034454882b1888a33ba14bc1c9052e06ee08384c5200e1b5450c81bb0366140c25d82fe852f305c5e782b1052e30349618c208563104c000429790ee222444289952d360a5c452843b10ca2fac1d692e6852f1dfc3c295772c3230742fb8296854f17dc2dd9462853f22fc97a837a852b31149888cb0852733248578c98851f06047e392ab1f0500960778b868023543c9888d1880130024350968928ae41e401280112a55097eb8b8c7080131294a74800884bb032c11ec48310e622da10ec29f0809077e3df881a830f0eb440e878717d505463c284c90a6903c610b88b6819b26a432f40a5939227344cd88f70b1a206cb4685690fce32fc2fb954c80bf2724a8889cc80bb017400882e10ff6466cb52888500bd01868cd88850ff65a949d9845b043603c445b88730989017e26283e11f9a17d43fd8fed101e3e8c1a683bf108212cc7f382df1fc204543d387570e5e0a7c3f68f7b13e643f414982951dca00acb3d962f1d21017617083c500223e8a012c3c51f290046468864f004a0044a8c96d52b7a048427b85070b8e0b843188459037e321c02e85d30b7e017cb548f931e263d347ce8f97030e1d740ef855704223a0202fd6a713d101763278025002254641708459190e5b54ade81bf2b0a13dc2e386311f2a017403280cd117e0e2433085510ab6017a02ed00313c63a047898f4d0b8208442ed8b4680232344012864f09ee141c2e382e10022046c052805d0aae08742c1961f2c0a0b7c30e82cf0b5a16dc147405d8ba613dc28386312bba5bb47c98ef71da63a0402e84ef017a26344c98915120e04c491e806105be07242ae40a585c2131432784f70b8e10cc2e7924f05da194440382bd0002097c7cf4011898a1b7424180250c9e13dc2e382e10daa192ca81821d086600442bb86650aae15542e984d717e63a6437487e71002201c4e6830b11ee1ed41888d05103608f412e402591a2009202fcf7d1f263e647a68ed31f22017c9374025a0f2090c262864f0b8e0b8425295ef0906190408d91c902a200942df85b92a5e222432b86510d7622bc45694b5202a0a9c26d84030ea600f43ca8e7f09fa3e5a012c151004a472427b8507070e565c15880a5007a59ac3cd42b1a0060ac416f8744870f120c12184f709fe1944a9783870b8a0af4aa591bf06fe22bc15384db0ea50ac67be8f9323ba3a0212fc80124260c2a024c2b10092011480340f381e6097a327c8d10c9d196e24495028c9f2ebc36e860d0b8e3e52326d5970b51192e86094072cf643b2320c2e108b1171e17088d1078907860f086ba8b5b43742d6865c8b871e1c45245c1969e2e84b938b748b5b43748b64553a306497c2a945a98f8a1e620fcc69903f116763b789948b233afc7b082111e8113ce279879a87eb12641fa42e180120b84b1b4193a5ee064caf9458389ee1abc2c896108abb0b5410e85570aaa3a622a9c99506bd13f63428bf089e713f43b5866089db15942af87432279137e27b843289bb226400044d7a2de43bc3ba9436843b13dc330821d23ad119614c85828867173c8f481f687bf0a6c26e42ed8b9e172c45f91f283ef22fc33141518d3e07dc0a842e191aa0022147d62d1efa43cc7c94221851e0b84176420b841639e41108e8887bb09144a74361853255cc8534359a60e58ba16ad0dd27e64e8416a94012bf10cce602867718050cc69d59126851f0b8474d423d99ce23c464f41f186be1d2c1ac41e190c211ba0abc5e70bba3572078c82b06f604543fb88c680df14bc2918eaa8087201cb52401b886e3632004c04302c603c45d3867900de002400d815681e30024021941501e1067e0cf8fe081e3002402180f1003615bc2f787db066256ec21940f180de321c00d80f10bba36746a788c9198103c6037801b0012010c7e685f51b9e055a00dc6a100130d84021801b174e058c33c8bad00de5bb402180090dba2e942ed911925ea2e6c0788b6913ce5c9c5a140f1823e537c442837e8037010c0b1801a8117355ca9c8cc8806f19e46d4401b8086002401b850709ee3efc00d8fd90116262c87e84f32a41006e021803700de321cb4d801b1409010e02180f1001211fc39c40f183c22e9c0218009175a19e41ef8ba50bb61ba44e3908109460c7c004847f04ea48c4699880d16d222144448b9b0db22654247880504d60dec185812101e259ba0f0c0430012128cac9847f0dba09d4918880d11a20f7c442888913ca2654402830b042e) (q (ReplayFast.packedGroup 6 0x17846c9428f801201742e0870b02860a3a385c00900ba17046998cc10b82017436c870b0cba1c863618c788e17271c84080548e03209c004465d8db21c9a316cc47262232ca0c4c1890dd11876144833880bb002413a805c816b2d4c9888b8280bb017405a85c117bd156e4e4881488b7026c0c040b580ba197405a845b05c2002436c86c10dba1b9c2e0855b28ce430422c8119019217164068bf28b83284400440b580ba19742e2861d0db21b0400486e7139a23dc2e087011a6602d41d08c2717f218b45f545c7842e59fa05ac5c70d821b6437389cd11ee309c60b8bf9091e1efc9c989e917d604844068489094602d487147018b8a192c26245c78d821b6437389c91262171c5e784b717f1187600485d50bb6187461545c797fa543c5ed455b939224c45fc950f179d017602e80090b8e1c0438595c50bba0b8436086dd1946039c66487bf0ab51c2e38085c700ba0b8483f88d50a87046c2a147018b8e01740048b6905c21f545ba85db2e522724498907f16d9171e02e82e10d82002436c870b0bba1b9c4e39081222e1c8432e85c70e5a1b0436c85dd0dce273447b891b1392266c36e87008e5b34cc68e47218db21b0438585dd0dce273447b891b1392266c02e82e100121b743ea87210e02002402e82e10e161b6436085dd0dce271c84091171a6641fc46a811b1472315a390c7d50b8f1b0436c85dd0dce34cc2e3470b80ba002439085db0e162eb436088270e3e2e6a385c5db0db20b8436087d50e161c9a390c6d90d821b9c4e39081222e017400487211a662e6a390c6d90d821b9c4e39081222e0b8400487d50e161c8425b907f2c9a2d62390c2e12c9a2e12385d64d0b8d1c26161830e8e03039c3df858d02ca206c2a5c5690a951bae1619417085207248108f9a8d6f126c8ac432f863e0cba27fd3c3200d017632585c500ba13fc00486850dd6197435b8cc88dd7090436089c91336571466485db0daa43049c280d119461efc2c68569028e443a35bc5db0dd1087609c813f0045017636086d90e4e017427f864b0db2271c84091172bc6176c4e688f70b8a002435b8d1d09121efc9c98cef0742051c26284a32462203405ac39128be221444480b508d20c9c76f82e9042e087235bd38509fd03b6076802c80bb171400487fd00b913fe32e85c50012170432584ff0d6e1ad466446b7939224c4b6e44ff8d821b6435b86e50dce13fc30ec80d0c391ade36c89c713924204498911704bd1ad62ed97288d37272449886c100211a0e3608726801b126c1cd831f10da2024243800d027e37fc0da910d07b213ba32ed5c50011193e31d843f887e464a325cd33001119062ed862d8f7e4e4a30ec147030d171e4e389c9210224c488b84fc8b8b204400445c1a76200222d6c147001914063df85db0a0225949e445018d8226844bd93d485774de489186bb00c20aec28096988b3311f4a9645838d0629f445a455d9a824c44632455b8d0a5ca4a2389c9164604842abc99b0aab1f9c2c6856917e5150e772854181ce30fa21ac685086914f62fb95f48a6b3bf45108fd28a67201cac144d78236135c77243338d0a0cca27fc5d50bb61a1461541f98dba07e227ecc752a1e3482277c0f7132a0d7c1ae83231bae0a9408a44df8db212da26bc4d701ca039c62a44d797022d52265c6850d024f7a004d3ed001112ee1d8976488b7176c2ee8b4e886b19e4602443388fe25c2178c5f50b3107fe36b82f0822707fc08943f587ea44421abc6b50a8101160228356882711fc9dc44058cce559a0f3c1e70fe90efe2498542873b234421a41618d9e058205cc2e101710e6629e9202870f14f4316434d89365a2a17fc39922c10bc635f8b3085cb1b0c37142a789120b9214bc8d11056120c03082170d5e22dc3e9821b06f655b2149d0cd15b9072e477899280c3120c10b88b88013002403081cb1a9e176c6ab41cb83960024149829722320a4c89d82930bb633046c28685053f5a74b9342978ba60a7c6648da309221a142ea86c1052e366a14fc5d30bc2176c6608d9309221a14b4e8297867e50ec0e4812109bd0a4e60f85db184d072e3508009039627941498bad028a53c489d429393ca176c5d28145051f53c412ec43d1b09072e60f85db0d42309a0ddc4cd0996242a030c7fb00bb20ac46888c72d4a22141bd821b04b9015660f91171b090026004805505c201746a78c01195e2e3c68a86c10db251243738c63138e090436a848921824204a81970b222e031c6a38ff713850176004805505c2017443695fb0fce0f1403081bb174a42242df8f9483771b6436086e711e227345c38bad11ee077a030cbdf1982332465187bf0fe1015600480551a9e300465786c10db21b9c4e39081222e351c88c886d11a21f9c3428d5700c23454052c7bf1645018636c86c10dce271c84091171a8e21b456081591aa201846318a1f088634fa030c6d90d821b9c4e48931138e4204511965d01d611244f48269039600b202ac00900aa0184248886d111a446436e969d2d3627a419f812103920a9c26f839c80c321b43f395fb22322f7c6608cc90d825ca44e489cd126223dc14981df19460eb46618061143e02262218cb080c3311414a8a2301a2063202ac05511a2018202ac009011202940dd8da31b1a015461341bb8db206ec14787e72e52271c4e6908111ee) (ReplayFast.packedGroup 6 0x48c405a8877213e4e4c67c438b936a0e2c6d443a98d82591422986d70dca271c840938d001a073c11d89c9135a26d41908d570c2251c481985db0f7e25cc43e856d09fe1e049004393936a1b0465181cf001a3454693838bab8e51c21a4c6850dba0cbe468978a813f002412c829f0d0a025436e84af198a34a404f8dad0bd21a4c3df85db0d821b6437289cd11ee4e4c67d968d1b2e207c055c5f701561bfa14fc259012a1b0400486dd053e1b5c33886e5138e27244e69081126226b447b96dd0c9600349c692230242097cbc588d10562543c6318c810bb61efc9c98c4f074240ba158cc590b82349a14fcc7d198a34a436c857c852b2354bc5428f88ee081c25f83d3018659f212cc8d5001204f636e84b480230044395813c83a35a24257413d802241fc04486c1012a004483f813d0dae19c437289c7136a42049c6812103a2073c36a84890ce21b5c918880d10ee191427485d10aee540c21f84c5016a18ea0e8c6c10d6904f6008907f001211e205ac14704b1027e36a8489198a1b04468942511761d1c13f86852e4e3622008c0950d82002400884af023604f436b86710dca271c4e48931135a02d4a8788d50382027c5af8df11d9a37bc30894a10c510046b448010826f1efc9b84011812a1b040048099026e074436b867109561b944e389c9210224c44af8295002259149c6972718d6316464084510242097c3df829f04b30e84161839283a331f46628dad0db21a6ca8341378dba1b0446881370ce212ac7ec87fd07521a5c3278609107104de63e8cc50db21a6c34140998012026446a861c81870edc951409991aa070404c86dd0d0a1ce204cc8d718de068c64740958d82002404c80c306920a3c04a803317361b5c33886e5138e26d40e88881213e2e9a04ac47f0012041c04a91c920f2428c09b8258812b0024b7882b108061b0436b86e5138e26d40838241012a128c1cd832f21320fcc803409584960c840e8809485631b041c587310dae092c19086e503a2271c4da8094851f026406183490d820024147803316b61b5c3389541138e272449889ad0ec50a3e14783ad05610a3e38f84a50486002439e831f02860a3c138473d80121c7c23f95ef05620a6439e91c8856310f4158473dac260c2238fc00927621c7a219c67105625c9c21947318736128cac9831f08fe1ffc9cf81391bfe03dca4092168e3f1b0438f873108071b0420185db1b591c7e10386c10716092c0e888d11eb110ce21c8c9887171b046c4871f19890d2600482ff0692090c2578671093211fc36e88d51276537c3b882812e561ee43498345204d0d2625782070716073c1a4438b96ce07441a4c8d51eb10bfe004874c8187026406184c48497351c0068cb8827b00cc5ad838b1725030e83f80090ea619c436e84bb0e790266360800904960f4c04c82ff21363f6c12080c300662d6c5b495412c8a272422489312cba2e9a061d09b073637fa04cc24b0d8200249f680c301321b5c33886e5139204f45c7800d16d210cc2228b78827b26b412083d308fe127c3608107027a0c848038197284221941a49128813312bc04c844519f5030e9f6824b00121d1406147638b822e9a3a2c6c10ce21b5c37289c9135a24c44e383d308fe127c3a282432b4605e43b085c1088a313a3b0c44519f105e61e9849f02f11d1636087318ce21b5c37289c9135a24c44e387310b820c86661800d1aa107d614c847f15a60c8424f83d30486568c15182a104b607d4a9787e104e11cc6631800d1889030e1e9847f093e1b042578d53276a36b42ed80c30486568c2228cfb02f34b3410b888b05964422061c6850dd227244988c7d07a6127c36e8cc52dca0724984888705ba222c6d286931446383c7e080c301a24ae40bc954284971b04125907f0e621b5c33886e5139226b49c2876317251cc60049385095d1ad6221876088f3110c6b9424b849611e436086d70ce21b944e489310886271c4d6873089571b5c33886e5139224c414a8761001a51a46314479893e002423c84ab0e89092e004824b0d691d8e3978ba68ec332c40068d3e8ebb1e1480f474d8dba1d323a9c6dd095e1d361d8875e8e8b19c436e873d91aa070404f87398d263d12398cc6b1ae2170611c86112cba288c0d085c08e5f21bc8b3424b895e5a1c63e8d730d0a092c2ed839d1b591ad6257872f0d061b6466283410d6a3362397c6c1139224c425d8c7d262235ca396c7710f711c0619286b68cbb0f4c14c83fd15764b3209ec107090a58c412c813d0366375c5694099820e0eb414c90a7133a0c84174809905924eb22bed50f1262272434144ff81a215f427f464b970e543c5ad461d8ce21b74bc545c18c52113ca50445b895e241405c891e880733145498d8886c3239448942db85320d8455f8402853f3164238861d189d0a3eae787d88137050c16d960c80bb050404d817e80ab050422d400d89225912004c05d0b82307c147800d053e01742e0864b174a1a144f286e9138e111467b872b09121b5484085c100ba002466084592a061b6402a832509360b0cb20464b801209d42e0805d0d0a1974660429f80124d942e0805d0d0a3304325829e8cbb1c0414fc29f1b0900362e0805d04ba18c405c800d00110a3e2e0828f05c201740048ba51a4a31e436194331262272413a865d19811c9e9888d6e8e17)))) (q (q (ReplayFast.packedGroup 6 0xd9c5ef848b27ae2d0c2ef80e703f10c8645c88bb0e8e1f943d587ac861b13b4aa642b1890e1f7c3a088bc854b40dc82a85251d790a7e18f849b1349097678986231f2d096646995ed038e133c26284870d9a234c45d834f117250249d2947f0cca1f3c1b3846319d6181c0e3832d042e21c43aa82590bf609741e342958d92237212ec2df11523e3c7bd921b128a25441fe84e725ca3d6212cceeb0ef2231a125ca4921be302211ec8db29fe444c12086cf0d5a3a849ec85b7284507e6095884c8397090424281b481c3537c070888e83874fb40e5801104b902660e1872b0131070e0e1907f098a072e0e5872b27da00440048cc10d0a367c0fc969d039e1b6437289c7136a3674ae3909e83f307e484089c72d3a027a10dc49f119e538421841f9ad8e53aa0e8d70b2cf608120e5c0110012072c04c81d118f207e4aa089c91262074410d8d2514ea367210dc1d10486127c4bb844519ed0826443825b043608f20fccd9f03a3120c56988d51276537c3d8888b04b6085c11e814b8e9655ca04cc0110012026463c86c31b3e027c4e489310295072e00893ed18f200440048d9f2a82272449886c319825914224965d1b39070e0088009038632246238c79066a31e446a800d21be31920e1c01100121b0c0e18d9f013e2724498872683871b0c008800911aa070c04f89c9126218b400690df0ab9070e66886d92a0a35ea0dec88711160f7a0c2c48f1102442a0a5c72718f104de691950f18ed038608f87f32b4e537c252824310ae217cbbc846f065654c4070411785123b3a052ccb1188a4624661409f8dae56a2044c16d2181020e24f897680fb20ac468885d0fa622ea031c5db026e12da02fc8d1027900460318089002217740ac86c10012027c01986850dae1ba44e389c9136a266c08b862500be53f491881c910ee190ca3886a91a4e039c2c687bf1b51017e00480110112018c04f811702b200cc34286250bba1ba44e6891b1392257c4e38967078a017c3f38807100201f43da92130fca2c8c3a58d2d1aae039ca5b831713b233fc19e807b089255fc186407d8daa0c2c052405f801200440448063013e045c0ac80330d0a18942ee86e91392266c4e389b50dae1b04a97887700be039c2c1944713b20484041807d04e20724a3886430d5218642c685890f7e1f0426a8b171aae25fc09288e280bf0224a97887700120044031809f022e056401986850c4a0f142ee86e9139226b44e389b50dae1b0436e85e90d26349c8088e311c5e184431f89a709d213fc2bd805e822f1a142ee907902425ac4a23409f8112115c36080110112018c04f86710bba1b5c37189c7136a12940ac80090dba046c46a893b29be1a4c43b905f1dda34ec07380e5039251c462d40a58bba1ba44e489ad0d82070c0528d190e5e349a070d53d04e1027e0ac80090dba241406088fb02364a243498eec80c7022439580892ad606f4af786dd001200442ee8159017219c419790792bae07e4283844500c622fc2df90e500023e0c44091cc80c700240de8089013e1b74008815923921294b198209030a41e40a590a3001e045c05c86710bba0cbc0fc85070392575cab595ef0d821b5c37189c7136a54bc43b94710c8a13140e88ed10b723e0c76b827b22ba018c06b80e10395074645688af2a8e1d820dec0890d8200440ac80b90ce2177436b86e3138e26d40de41c39aee1cbc6d441bdaad61b740048159017219c419784870dae41e48e4814b037a07e40e88445038507462df86931f81070e8e481c908120cb425282432a5e20bc43b841f084a427c32295a3058a0a9428384db239a3dfc4df8f68813f027c0084089802217740ac86c1028a1b5c33886e3139224c40e181d104965b7412090c128ce122408c80c7087a32e47fb808884970744008815903861b040a286710bba1b5c37189c912be24c44e389b52102562cb2281cf271a114424584490242534412595c5101a48c443b864509d258442e885770cb631641378c8084973454137979101150746008815903861b040a286710bba1b5c37189c91262121c0e8824b063e128c40683af280e4304a33844507ba3fe41cb8c98849700440e181d10d8217740ac81450ce21b5c3718487139226b42228c99087a32e435a865d1985074636080110bba05640a281c3090e19c436b86e3139226b44e390812c8a073c9c6848b0242074418f880d24620e5487590f1086637cc21141d1a446562c243824b088a1ad4670865d0641070e3608159028a19c42ee86d70dc6271c840809f11aa070c83f8542838723540ac958b20fe437c26b41458012030422d40ab89d218fa04fc159017219c436e80090529025622494d08023025400482590022074439586c10dae19c437289cd11ee272449889c7136a192c04f950f0d4232042ed950f2c5607243df81df0fce5a340a2952f18ee21dc2fb92950c89027e36086d70ce21b944e489ad12620ac44e3401184b2004404a86c109060a7c12086d50d0a027c36b86e5138e42040558b692a06073c91190c103862e6c06386b68157096404f80ab13e2002434282070dba1252055c0090d82096414f809f06921a1436b86e5139a23dc4e380950dba17a43498393071633242ed8cc90f7e4e4c64c968d103e02ac65f438b8d821b5c37289c70726273447b89b5039e0ea41c585db0f7e) (ReplayFast.packedGroup 6 0x5b6c565929f0026001cb0e42058da20d3423184272e1d078e0f18cc7184a12d41d7804d040a35546d58c7f092253ac49e893114ea369a0f1cda10f7e081463f83f308ea543c52489351aaa258c05a81e319f9081625a8c251b4e19fc1029231016a34cc3e58cfd0d261e1c7e742059b4e120c1208ff707a6081443682bd08b644a43a583fe840b331c6aa8491062a309424f8dab29d619ac4a0887712d2233c10d88011d4e0b1c10244b5896a4fb465444d7a7da34aa25ad3ed1ae90aae8c282ab0b6112b6399933a89431b441e984272e1e59fc231834c884f120c2518873084d0fae1f587cd0fba08cc1bd887110690fae368970f2a1a0d4c439880907d5013624186d10ade17c423082cf027605040828023229a16ac935804b0f9a013422d837b118e233c45596e088f30484230c6d10ade17c48f89191059e4dfc28181050b5e49ac1bf837b0c3638a435d442790e211840fd910926160b4410b409388ba024a1d9c48307a656fc053849f07665acc09d802303625b321efc5f123210ece2f880a702fa0ecc21383de88c31b441ba930b04b50ebe0a383ae884f15bc2f885cb26fe15bc230845d093e1b44213842b142a118c25682e288c71f343ee825a84ff22e445d874704fd0f7e2f8856f093e1b448f885cb06ea3a9c216842b00ee0f6c08283de883b04242b785f10c06286a1efc5f124d60b021ecc7dd06a50ebe4068ae68753175c2c340ed81da12521b7c3751195012624486d527a201221add4f9127e36da1abc0a92b210d16231833d88d20f5c778430d845a194411b425791a217f48cd929924ae173c3bb8256852f090c83c84a529be047ca98872c84db23440218296841320ac468919911160822129c2412182507424493c7284a4a9c88687d310e901160228da081370e6c18f809a83d3050401141e39b921c741d7833c82f7051c2fb8b20823b00b413540f7890e0c7c1ad90b30946564c1518ff91012200c82486b306150116083804501ee05ecb2d80a7075a4ec41f28d7505324b9c439811c82f7041c02280f71b1654dc3ef93b101ee0eb405386a70532047618984b5061103de2d680f70f6a05dc08e8179028706f4255411d81ee1ed46ba8143090e369c9c28c7f023a05ec0688dab26ce26cc7f1417b90da201c1ec40f78b5a127c24380f707a605ec70a95a3037a25dc25541bd87a6121c445825b042e14da0bdc7cf05ba05e425540f7a70a31fc6ba80f701a2369c6d79367126a24cc4cf89af092a3f8c6cc8dab0bee13dc0f9888d06ae0c34b2783d881ef35d42438daf01ee04740b94177864657620b9cd750287110467e411d893e0eb4b47835f06ba06f446740f7893e121c3e787df05ba09fc16288cf11561c6c886968f10420d146d38cfd10de40a2022c0f71b5e34ac02284791b161efca9b880d028e31fc2518d2b074250a40bd945f0722174c2fb811d08d2117c6cc95bf1aea4d8c6d34045894636bc69587bf101a48c405a8d33105e222c67e8dab1b921e1c0228c7f07e6050c6ba848307a64b648a79047064a085cb7996df0ece3bba0a1c71d12c226bc7f18da6808b02d467e923109464304a0e848902861f2c0b98045083a3a4a07bc0f71a56355423c83a918fd03de6958daf1aaa1efc24f9091198e124407b8cfd07821e1c0a18c7f07e61b2423a93c912ba25944af908111f227e412993932d1a20640cb85d31b321f9c054886d030236ac09086db04da072411641439a5636bc8609407283a01142608d751ff6015432640f79aaa34ac6d79091198e127c3df80a701ee31fc1f986c908ea4f244ae896512be26d447c89f904a65a340cb8d99046e08b4332868d0392369c6d593690c221b6c6ba83df0c8503de8609407283a01142608177271d026eb06836f0942050c0f181e9013603dc0bd44d587a659ca25ac76f096a43ba186c5f701521a3427b91f30619133e97a827e88631a3427b95d30aca13b43a18430896b1e6402ac5f700a912ae24f9109261214cc467417b814e0e840bd44958bae56ba0dcc8e5292106c60d881b9004511e636a90970d4d0b3636a9097278e4d04a1241778282025c36a9097008a127c1e0817705924dfc16696c513b60c3a1f8c3ad07e1119647783d10e19116e40082bd06fe0dec41a443f9a3e29246a444338aea41d2218d54d20e60dec8f943d9911a07cc9f7842d07b20b2407b888d093e121c1d6855327de109616483db09dd108e346853c883f23944808bba8807121c1d6818c863b15ac3f487b7063a1ea21f9cd2b01de31fa1f8c17907a60c8c95443df90ee138c15e88ce8563565c158879a87bb184433485b2875f35d418a84830d6d0ea65248dae87271844334834907e2189a1c5cfe313664da2150c2a10045023604686890d5e1ac42ca86fc869f04848c343358ede16a2125c48306cd07e6af588ce80e301c42e6410783f24efc08341f9820e0d0408393b52bc9041e0fc8335020e5dac5a6410783f20cd46178c3b020e2f6412584bb17f5092e46a824a831b063455f8464820f41fc19a405d8daa205c0d99631020e090424385f726fe0d3c461880706162654aa5834500ba375a1a7c5cd0b9e15dc27d82e8869319a46f0433583f23092197c3ad2cad096609f880d0bee544a0fcc16f04b207e4613432b87424d720fcc725183e30045fc8a490f7e2f3c24488d3287e)) (q (ReplayFast.packedGroup 6 0x1ce069811300e62d045c98a31038501ce08980d3032a02e436b82e1094a090c36e8073181a2f2c3618341182a179c37389cd123619bc5188c1101ca538c09088d504e21a4ca6f89912c0e0d4477640738226070c518811301a6065405c81c305c2090c635954120f22734090891b088a33a40398d770bce25d40b24073a39212943ed95e90bde01ccb014195832a41ec04c411381a6044c5a084191725044e069811303ea30345fb8bcb289a24d41a08963182a0ab42058c1083eb044c0e180d308163464635868528961b5c6b994570989044e069811316822e4c1fd80988227034c089819588ae3032089c0d301320fec06986250132129436e83c51aee1a142f381130c621a4c80c85eb1ada19343ae411381a6044c06040d3894a53a49f6829d06461a8406940df88fe07d2069d72d00661294121866f032a07140698bad0506104c06f428380661b5c12186e10bb60a0c4be8ba481bf5cb401980d317362204af78ba70c2219bc36b84a5138e272c4da88f520f2190c17c81c9050a119a069c4a50486104cb96803308221294af7907905f206540e29629139623d44e383110bce04844da866f0dae083c12186dd13ba511c03d80d101be034c0728237097a1a446ce8d8515f2141c308888108760b5c0eb8642862326d43378d8d1b52220421d9471062233fa208c1950dae12941218c8118f6179c9e989c7139623d483c82f90822104e4bb84b8882326d40ca866f094a57bc6388881087651c4627831183920a162098703050a2194050941121050a76191828f06461a8484884d72e5a50740e29579078a00cc25295ef06222e6c5d690790506048414e843b099d0c4636b820f28961b945558d1d1a5a349c4e388810bce26d49e081c903b6075c138812113ba10eca23807b004e336c06880d301ca0c4418488e91a4a1044baa95e689af5cb4a0e803316b6320463d84d7212231c226bc6d70bce4f4c4e389b511021d449e044cf96f211b466d4323ad120c8a20cc40b03850ade32184190c32185c15b4323a7da0c8a236c5e72f0d0cbe2f5869886471a8423682e1006619bc83c81210e560c8c0e18b43179e307c197895488db1a8423684b5878a12c636e875e88db472435083c5048600242b7969b1f2e1b448df4467973610ec5bc443f9a3a19e4a25443d8cce512a1fac67918f50fce3da8b22879b4094a2643a5874a19c433d43a5980a199c60343718d0a2f520fac1f525410dbe3378679191d09ee1d682da80b70db41b8827b00b5044e36e8009079a1a6408984c48203090c8e3810086c319bc019432f8bce1774618432384861b44858856f140e4722155c29908fe0ff4966819710ca07fa151d10d0c3d07a68ca82aa83cb0794258417d8be24ebc0f4817c84331b4c1d240e180de0382106c45d24f9078e0058007041901be0f1806f0549078e28e85290a563aba098cf1b1e16086473c40e1ae3a3aea022c04509760382066d2f5075a0a6424388bb116e530ca7786b310e2568c46688cb0ee20452022c0cd2b860112066c13101c21c8c09880e1019a133a0d6c6b306de007a066c1e3065e03840228131093e06b42368977064608241e9820f07e60d84436888d07ea116c15e86af05464dd4066835d020644721b0c045041e1a4c1b08f9687e7127c10787df05ba22bc45583f300020ac434983612a9d06b60708487035a10749c0843c865f0114107832f01c110f6104849f01c21acc35c82b11c2634042fb841d02ee13e4185441d8f9e1f7c16e8e2905890fd6436845b057a119a169c6d50616222c169925e86c3083c26d413181c212ec1fa405b80b60d8409843f5808a083c69b43f3915622344dd82c486b708c411680a90d2101161ad83f301c212ec022434f82161f8c1a743f3873a03821adc6d101c20a5e08587e32ca1078e9c280e183c61074241968503c6166414b820f083a0fd41ad81e307e6120c08f826d0fee038214bc3f506b610740f18107090620acad3972d052d0d6e1f98d8b198e10740f1826d1b56369c1ad84398242095e3fd8256884f120cae5441d83c616641f986a684a7234424f825287eb23440f143f3a76a078e0f193ed1b5d0ece2b793f8869f1b44b2842c7814e08d2156c47527e10a3e383907883c75a2426b81e327da331a0f1c34f03c60ab410793cd008a4f3425083eb051e362a156c34f03c64fb410780451aaa17c41638cfd07820ab46c593a321250ab610780450be215bca0e8c7f08ea1b4424183d322ca369cb3f8dab10e6184433483b7055a4afca6742c7841e01141d982c71b150ece107804522ca0eca1dbc6c707a64a841ff819710ca52fa1a7c34f198e11f465b83b7088232721dbc3b7277610dc65e434f83c60d3c408820f075e01121a7c1e327da35d421b8d8b1aaa083c022940b18fe12446ba8da725860f744978dab12ce21b423087e7069d0e9620e975a83c712d40f18d2b17f60e9421e8d1e874b23545fd84830186111466e41e3896a0e940f183f3084e2354205907f09060a0486f83f5116e139c21c84ed087a10fa276c43d1b2110e6639843918a5139e1db8570884f0e9420583a503c6109c25a44db8cea216a213c49911aa120c88882811196200445b95490fc90fce2058106874b078caf242c7809a0a3e6d58fe91b4d078e25a848307a6078c83f88d52c9a030cbb2828f074a) (q (ReplayFast.packedGroup 6 0x12040db86d304c2034479092db090206dc36982610fde12445d386bf13d215bc11181212832464415e85a1225106b60398157028a00cc0d681b709020b8436a900701a2561412e82ab8ba62ebc34684f705da0c8212eccc913020b8436e8ca3130633043df86e91646155c4e441ad80e6055c0a28033035a0b841e28b691ac212040db86d304c203f42c792db0fde0344369824113062764a23807b024215bc11188e128321aec03c82bf197e200430d8a291d3d051601982e1078a0514155825d09220be41568da9056e179cb7642ad828a1b747ca82ad065e1b0c1b88f9685f30974248803305c20f140a286bf055a0adc5d686bf11910ade36e82b685cb179c66442ab84ba0aac17286bf1b510b965d6969b2d410aae01982e1078a4304068825d05560b942f38ba68557051436e8f951e420aaa172c25d09221b7401982e1028a0f1435f82ad056f179c4f18f972876153434c42ad828a1b744788f950557278c1978f9684bb1b7401982e1028a0f14b548f97065e3e540d6ccc90bce2da20bcc58b0f7623b20abc157035a12ec0bc41ad802234fa0bcc0111a7e06b46308d130022350c0088073195a1b6494089c91262543c2058d4082af00440398cad171a05e468980b91a7e4e4463086c32c52271c4e6908111ee488c69e849300222e3446a8eb5146233cc6a2815719be1e1c40e87e71275085e26680290c5105e60088073195a1b640d68c61289a24c44e48178835b004483f8d3e82f34a046a1414389b2008a008d3ed0021044e23b88d5093206b41df83d32eca2b2cb6d888b05920bd495083ff036202661948216802300440398099195e354c08989c7080a3542089d081244608246a3409984da004604c80110cde0d2a008c073013232bc0088d5681a706f4984401180220974a0e84830db208ec0398d5318c61b0ca7989c71392272c840893112be26b447a92231a8e0f4c24f8d510c22034c0bc8d4f0bb60aac6708113053a3724ad181428227354c6a8861110aa044a14ec9310b0a15ec128844f124105e60b190b107e221946708787114a21dc25540d38022351c6a88c630d862b0424186d9041e34540bc84752e36093c1db80d1005e03640cb82870802219431384c70da2127c36c823b01a60cfc14e81c90f0e521498440d388a2114c19c80d3134d0a76a1d833f000625b4223425d9aae097400840df8bb6037a14cc1d90309097601984830db22e3c2f3937b138e272484089312446351c1e98d5104ba353c14b817918c60aacaed80e5078e065c6ff83fd1fee0d1c769429787a6120c12081b7200e3fdc1fe955d018e14fa12ec0331aa2184435f83d3171e179c9bd89cd123627244d6829718c6512c68a90b1055621941e38ce103fe189c3c3819704ba3e5497e8f98852f1b4424f83d3171e120c12081b7200e41ec9bb8ff707963a740688871254e4a4c948816502420b04219960f140e064403b96da813301cc04c8cae82f3353c63184b71a2902664ff80991aad03360538403075a0b6c9d6950b019a21c42ce40998022083c8b2809902f2507436c8d590dca273447b89971aa2351c6a78c63091e176c25b943b067e345409081c908463534149c785099214c4142c4e90f0a5a3440e87b50fce05dcb08943711120c2a0bcc6d91ab21b941708d47091e50ec19f805903a6355c4e688f7123627244cd895f158235445c78d151a9e279407381230f7e125419d8169272600ac474409993fe355c0268b8f22ca0b8436c85e70dd2271c8408d47091e09ac09085e70dd2273447b86d911c2179c68a8d4d28961e14631881d04461f9cb07401180222ffc04c840b002234fa06fc1d92ed100469f6801080d3126446a93da802301cc03480110da20a5c04080de822732bc6a88d530db21afc9fe92410691037e6578c011aa2037c36c829281bf300468a8d5114ea318a034c0df086a004446887fb233604f40348fd881bf0a141e3807301be02e408982e10dba5e2c008829905be0cb42bc87e30d263f447b98737052225244f687c70f4a1e9c1a981791fa61dcc10388bf2df23eda142c0df0dba0b843af40df81be1b741e286310ebd044e31883a481bf00cc1e280df1f2a355c2f38b8e81bf002436e832f1f2e17ac1994073ad1201cc19180df1a7e044c48e8cdf212210ec69e42838d86513449881f5939258a2089c0730646037c1478d3e81bf4fb45c7941d18c607d46a780e50bba1b0408980b90dae19bc17289c7139226d4498824d032e037c6a38881288e048413881c928e23542089cd1502260a0a0fac40b03e90a0e3508d5683eb120c5c792b318c61b0cb428d570bce044c68a82e1017242c4abc962910ca35444e581ff11ea065c06f95ef1a8e220421d88a519c21dfc3c282992ade3532089cb8f0bce318c3618112802330040088d4e832b30540088d7c81a715a4bb64073ad12034c039819503ea2e4c48e8b77212210ec5c841f5832a0b8403980d3123202e435081f5123a424414185e711aa575a141cd6b087633b20fac6d71aee31ac2f386c30dce271c4e489cd12d626d4498891b11ee19bc0fa8d6f129603943c195db29a205940b480290892112c090812504e2514c0e48d6711020ada0fac24312fa12f406880ff11e5065603980d3032a0a3c5c9419580e6034c350872b051e34646358d770d86179c089d59d1401) (ReplayFast.packedGroup 6 0x241f0805d013e126c1e982b50482519ca0386b7229e04f40d9832500460b4c455814b0fc90ad617282050012027c1f0805d0dba4a243498e0f07a6120c87a86b706e65b6c800887305690b9610280090961027e07c8205028a002494481c302722f7c04f8321091e305a09cc00905c903e646a83e121be0172067c325027215cc07c80ce827f04fc19e420587c201741d7820485d30f4c24d8483229e1adc1c2835485ab1c3c38883d8840b0f8402e90df07c2017417a820505d24a22102c6dd05ea0f8402e84a30ade203491882d509061b441f5820526161a4c1ea95491c1e11bc17183772c1d0b561f0805d2462203436e82f509460f2423b82f30ade0b542f586930b9a172470783770eee1ee2179c6dd0d3202dc3d08e891f9e0bcc5bf961911561e8a17ac3e100ba0be494482f509950be61f0805d101a1b743af8f970c5e1a6217ac80d0c5d0ba626582d591c20e0431742cb8d861b045e942bd9ec2084c7a042b797922fbca878be8849f11d4361824e822b1e3c3ca8114856b120cae6427f88d20f5c0fd838c841711dc1b5418587360c7c23f9480828b0f8413a805c813f18c4944869d0d820a6460c4099a446076484089c726f658a434e86df030901761268631056a093402e863100bd02065ef9223182d01760398157049a020404c805d179e1b0c5ef84910dba11fc31884c329e60cfc4e381c906221a4c4b383d3093e383cad18ef3062a06f410d405d97be124436a847f0c621b742618c210d7e1014308833f28765a844e4907b03b204845a189ad183e305c40b827f032e017431484c918390266040824d02ae01cc15b81c32162219404c81c5001902660a2809f139226b46229655198502060398081090609340ab809909220af416a83c50782056424f83d30c621b7494486931c1e3fdc10582cb039212fc88e8e9d25420c0c17a842910ee096cae087b10f5e586461a42cb85be3d4cb1c82f505f60bf47b98e891f9e00ac2568bba841718c40e78f53097e4474105830125410af631882070dba4a243498f53039e0c4204cc0730102093436b8631251205145ef86e5139224c46518cc314ea3112040c073049a18c425a8157057a1244120848305f20f0494480811fee0264b6d925f039221dcbcb833e81330f4c24182f505920b2c1ff83fd01320ba2040c6312512124404081c3182e0c8434e829886430cfc188c1d9182d0be612682d58c6212c215ec631096a2f7c04081c2856b235409e42ab8d0234ba126d3ed049a055c0268073198a124436c80331206271c840843904d50a163408c7682b71b4c0ad810906610936136804c818b0314011413b8d1a04ea0d6c679194d051636186bf189104ee2f8813a81e3120c25980f0819b1b645d688ff19010186433861310f60f444de404d82ae051403981ad0556013463e95790d86124436c943b02421b0c37289cd11ee27244af89311b5a1b746d280611b3e176c25b8d2905ca033467d8787272642bc3da87e7049a1e843488d970952132481e424d8bee4dfc11fd64924ae0c2a030c6d10be215bc8c891f126fe0f543b982bd06a601848588d29062e11d4213414382420724211413b89ee02a4470855f028204ec0a141878d861afc649404d855601cc0ab8145035a013464080370d86124436c833f28761b940e48121139224c423080091b46108ca878da91b3634b426484a91b3645940668d8d05aa1e8467f82b50f124022026c157055601cc0a281ad009a00240e2823f0cca373c27b85f7015215942af87430cf212446ce85db13d2048422d8186847f08fc0ab40eb81d6069c126423f80120714248943b02420cfc0e4842305261b6437289cd11ee265c4e48931025a0164142823f1b3a365425b91650f0a349c40e80cd06d20b543d08f868527176c385423fa2ca07242118931047e033417c829319ea10ec6c142f99b0a10ec67b423f9a1624c40e482ed0f0a207c40e87b50fce1fa411f84c90a6213a4b089699286e5c3c219887306f508fe4988af91b0a34940e984752e3603a43de823f049d0bb609b8d92850b00240e284910db231e463d85db2a0e19e44f4938b139a04840e4899711ee108c63b87852d1a13243df8531050a3162155c073198a01cc0ab8145035a0aac6648c45038a260c8b282ed009a33042ed86e9139224c4066969e85db33246518a49009a330211fc465047d0aae0268008835b0aac0d6808129ee0b960e18c2285570b94155941d09221b646948c23062e1a140e1815b1b4a1afc9fe833f2e4e271c0e48d8912ce0f4c231821a85cb0aac66242b7a0f6070a0d6d4f703590aaea0e81ad810200220a2c07302ae051401982e1078a06b48b282ab05da0b945d782b70d1a3e5c33c8b5f176e2e245248bbe85cb1b641728bad170e2d6c25b8ba485db124417083c50da20bb424886d91c0237fc6fe82e105ca5bb43738b87174e2d6c5cd89d30cf20c5c23a976912f215bc7cb84150d76192400042e5838a23c2155c2e105560b94b518b751f2e17841d542ab96d209766518c4513060f320d6c07302ae051401981ad04ba06dc24082e10daa401c068958505561b6417086dd1e425bd437389c9139a266c47b8bad170e2e943df855503bd0976019849104ba0bb615b8bad174e178433c86bf17461534a1d42b78db256542f39081138e0ab69408da884bb))))) (q (q (q (ReplayFast.packedGroup 6 0x50ecb50833f1f2e292409081c90d222e942f582d508564dfc12d411382a20f8400e80110922027c361824d0cde0cfc0e48112830f0f8400e801109220544361824d0c62027c09b96a1067e07245c38113aeca044c1e1415184920f8400e824d0dae18c4039801102a23354a7989c91262061c0d6d44b16d2102c5b6418789060f8400e807316c632ac65185e70932235446682810fce0fcc45b41518d86092436b8151013219bc0c386d107f23a5a0c3c6c30dae19bcb14944b13925b245ce4151892218c409b96a1067e07645c2414d98e2026463e414b9a3a0264694413d89020f4c9988205277a49dc011411d846e08b433296e681bf34b468e8d2501be34a2016c6dd174a176c3df858d0ad2171200ec09f283a007413a802d023a328a00ec01d005a047407c41378cde0ee200ed5c5005a007408e8c58803b1b6436186e5139623d44e389b5139208ec0168483013e128c08e8d2d1a4e04dc6948fe90c2234741e984a10362100400e8d251d3a219466d81b30f0e0a744528dc910ee0ba421441378dba027c1f5802d1a4a34b42ed813d0d86459468e848f067e1b6437289c7210209ac4e489311a4e27344cb899b026d04f60ac80e502363b644928ed6826f074c0e4805901d62aac325813706ae348a09bc151099210ec20f856d01b61622016d5c504ea00b409b811d188904de13a802d026e04744c14137805a09d408e8cc901da33041f5813d28960ebc5b440ed8bb640c2016d5c5023a00b40768c7a823b23549e6820b029903b601686d9013e1afc0768159026e0e7c64083f50dca271c4e689b511ee047463e8fe9003a06fa08ec15907d631e408d80e70f7e5a3476c868d18ed03b601686790d7e1b6437289c7139227344da893111ee052c9e68c8101da31f47f48c710942007463c8641189d03b604f93cd14ba1b6435f86e51392266c1b2916507d631c463c848f28760cfc09081c903a603b42118c7681db1efc076402d8db200b408e86d9030e4f346d481ad2af212dc1f58d9c835b1b0c36c86e5139224c4a878d9d07d612846d2827f1b0d061e5d3839f029900b636c802d023b512ca2485e702b204dc1cf8036805b1b649408679030e047436189c912625c440cb950f139623d44e389b5279a128c36c848303c600b424782470c220ebc0d681c92b8e190a123cd9f094236220f1cda31b5a12847f48d8c805b271c84086d904d2072436189c912625c440cb950f139623d44da93cd0946120c0168fe9075e06b66c284012612007443288770b8633da016c9c721021b64134826b0d862724498971103365c6c0748365161200b208ec6c3139224c4b88819b2e3603a4a8789c72102027c0c393cd0db20d948b283eb1b0a2be4247811d04d1061e36c859b029705341cf814b07d612842578fe9173500761e9834d003a45f20a6c09f026e078ca0e814d2d5619bc16984ae829b4fb409b96ed013e078c24182af029a061c5c38b5b0db21b944e489312a1e0fac5d24187adda1b6437289c7210212bc9118b9a829b027c0f18483055e09d4b4f4137813e507404f81e3090604dc0c382b5048e0bac96d81ad05d619e415586810db251242f3814d1b650aae0a682aa85d71b64337867906de34d42068dc0835b4b6c0d642b5813e04dc1b092db03c605346e741ad829a4e520c3c1370906078c03d8275013e33540d6971925b6038ca268983126a091c48d82eb02d104de04f941d14220be436c81372896027c0f18483055e0bd209bc2f90db2027c15a92db03c601ec13683eb030e27244e68931132e349c6968d2513ca05340a8813685f3027c0f18483055e09d4508969e85d7178c2f3814d19990ad604f81e309060abc15a86d905d6512c50882f4830f1ba437285e7030d0bd6627843b1d2d0bae15a809f03c6120c1578a1100660bac179d4f3080a316a175c6d9138e42049118e96856b120c0f1807b04ea0bac1798247056a0bd46258cd901c6179c4ec42f58dae512c61e843b18850bce01986d728963112175c275192e328c15a843b19410b96139966c855719e415542b5813e0ad40f142d3a5b6053605183bd029a09cc470811a85a300b4a1d42b588ee0abe1e981b12ce90a662a096bf194909fe24781d905321a7419f424791be4f3a0d8c3d3277a08140d841e3813e09d412395c527da0f242518483101a48c40f182eb071e0e44869877908d20c9cb0885c683c7128c116830d21e2078caa4827f2bfd015e02b89892835091eae2809f07a64ef424182050362138c43893ed07a6027c9de820503623a7424d83c91bfe1adc82382d11116497a102c2470e0107c692496e8837f10fc63841b38d7e101430892428297192c5d241458cf2367207cc6791a4d027e04f80f907c24ec402e40f987c2017404f831f01f2426c35986b9101a48c420e87b311160c2a09fc0011ea218f47da40f9819e027c05c814501f204fc1f0805d07ee0b2cb1489c72102020209fc09f0dba0f8402e84a32b260b8434986d12512383c48740cf813e0f8402e81c3019e02e433882e10dba052c84d86931c1d033e251959308fe0e6c0678dff0369033e23f831f0736042c067818506be07c409f80228297027c1f0805d0946564c0e1831f028a1b743f183eb09ea0abc1038693037e463a04fc09f07c2571402e401d8392007209ec6d7075e00ca04fc483040a) (ReplayFast.packedGroup 6 0x83c00e80ed04761b6437289c91262257c0ef8c6b18b2320463c8c6308e21efc2ed8501062e124419c938b13d203740e982870512072405d853d015217dc63e8ebb03aa09e2001c1d90032000c23095788007071400e81bf0db21b944e389c9139a259c498895f11ee000c6b88b0118f636a46938d5108e224a4b1383170922034407480d903320cfca1d86d100b217c4b2888e723e21ed44ac84370fce0ce440c836d0512255a001c6d90dca273447b89c9135a257c498801d03d64b0c6bb8d1915ae055c23a824f2e360c5c24881a701a2036419f943b0da2000c2f884612ca2449c4a28d7323e21ed426387e7067220643c3839283d71b6437289c9135a271c4da8967003a31ac62c8c63062e124419f81c90be215bc23085cb18fa05348f884e90c2221bc3139695098e21dc1d9821b0fba0f6c1c141d980320ebc0ec8679198631ec6d48d2709be3672031cca319923304077806283b30ebc0e28019003a03b436c86e5139224c40f58c7b03b2349a0f5c1c500320ebc07686d90dca2724498801d03be31ac62c8c8118f201a46278437016a097a0efc1d903bd059e49881e2820b095c0828c870cca006400e80ed0db21b944e4893102ce078e0ec8d2703bf4b0c68c41d9aa1e093c6ce81a91add059e3328105190e006407686d90dca273447b89c912be24c44e3823b003a31e46358c5914ba31ec64084710f7e176c0b38c63062e1244280831d03be0ce419f943b01ba1f9c3f5805903a60bb434685f718fa173430881d50ad2269c453803883a71efc4d6899b03b1059e00e8105190e1b6463c8c5903a6313c33286e50dba02d40b3868d029903b66228ca3198203b466441d98752132435486ab07d2189a0e9c66500d104160e286650032007436e81bf0db21b944e48931020a07640e9892883b3199436c86e5139224c400e86dd1a325c6c0e9c0d10da217c48c884612e2a449a082c665038a007400c81bf0db21b944e389b512ce1b7462c8c7b0da20ebc631831709220cfc2f891f1232211840e487e709d231f4348814d06da184429c84fb093e0acc31f9127020a21dc1068ea682cf31ac63d886f139623d44e489310cca02ec3488785114a110421b887702ce313a0dfcc45035b32c40c3c0fb1985059e63881f3282d052e06889288223134437340198e560062080c9ad214101fe92090a080335a2400c810100fe542483c8c7b1a4e048423686a11b5101feb448019020201fc0888283051e349a088c28f18f504061478ba68033006413a807301f74b0c49889c90cf211542d94019803207b4b44950904ea0074635886f07ea2d6c62c907902421afc12186a119020f142f386e9288e27744e480d101ce26b463c86d10ade4894080860f0c36189c07d84c70bd616fc2d88c772a5e5d5480640d5911a505a00cd689003201fc36b8405139224c4961828f029501fe1478032803300641478c5880330a3c13a807308e2044435f9689006629746318667080a0c5c4e489cd12be26b448d88f710de428421b81b3033a06ac63884c703d609c409086a119020f142f3826f1a16059c0b28c7900fe034406a86d10ade239489385b1131616f400c88ab2836405a088d689003a12bc20289c912620a3c088414b803a00cc5c9843d1a3104de1368690819b004c40682730ade506202dc05b27a501a63df85db0ef61b8202dd721103d007602d83e1003a01cc04f806927da50746224069813e4fb4a0e81c507c20074126863100b6027c034941d06de4fb400884910dae0cfca1d86e50392076409089c71392259c4da899b019a0c5c6388c7b0c22082424f96db19024c24159887706da18fc3f384e92c1e173c2e88c790bee15a43df83a918ed033602d809f283a02ae9f68c5880d34fb41f0801d049a18c41b093ed07c200741268011013e01a405586bf038a06dc80380d1174e3c842f382091b5102ae1f0809f003a004412693ed00d20f4c248848300b61b5ca1d86e52d4204844e389b516b62e9c0db93770c223a7443882c106fe0a5c43b80ab2c1d01a603486bf0132361a034c491067e5a840ec8b9a80b70f8400e824d0c6201cc09b8cd529e627244af8931138e03343618011090601a418b84752a1e5c6cb8880d101d203640cb93ed198633040cd805b19720f4c24f84e32542219414381b30672131c3da814a80b718444da89670dae1234440863f09d2056402d856f0be245fa0a5d0c50d720f2a09bc3e1003a0934337813707c200740088491019a1b0c1268631013e1b74a79833f139207244989711032e0d6a09bc14b04120f84066801d049a18c409b814b07a6004424886c3067e07540e4943b025e04b49f6849f085621dc318813704920bcc4e688f7139224c44e389b502421b5c5558d2d1a4e184431f84e902a20f7c6924151936a1b5c308863f0d86176c075831d11ca23bc4c587831a161c342788867099206ca0a5c3e1003a093431893ed029503360668209019a120c12483e1003a0934318807302a23354a7989c912625a145b6944d0682328a0a8c6c304920f8400e824d0dae18c4008849102a20d8419f81d91d2d05461a080cc822719bcb5040cd84920f8400e824d0dae18c403980cd19aa53cc4e48931035a01a61f0801d00e601a465140cd82a20f8400e824d0c6200440c38113078a1b7424f849107a61b0c1249579019a)) (q (ReplayFast.packedGroup 6 0x50427d85ca82771b0406e8cb1198a332466185db00fe4f4a088c86f291d043e36a8489280e43040cb80d1002e35c421b8d8700fa094a084c003280e43040cb80d1002e02264968da880f31b746b78049280e43042608097086e11046c28cf706c64e3c16482c701120c3c03c85450d21037636b86d91989036606880e7200e2e9c0cb8667036616040ff40cd8bb614eca83409382ca014447440918efe1c22027ccc3002e32fa015d4072182519c07a81af092d005e36085d5099219dc01589c90dc21a9435180168057266c4d69652803720ac468942528aa04cc8cd40138056006c5c380191946000c00e81351a5a004c69386bf0c0234541118d330199004e00d8019194600ac5c386d9000604d469685e700664dec4e390812b2a34544e6891b0025006e0018135009e006c01580030da6006424481e70122088c04986d9055a179c37486651b9e19841ba862e812733244c18b3481232da4ba58ba6809f006c0158033080a013c6d495791669013e2028ba68037000c09a804f0122271c84080030032007404980d91aee022c699801a81b3271c84086d92b2a079c11189cd11ee179c06c8d3310da22343f38661103a1a343c28d4c81b327dc066c2410da6489430d856f0912128c918880d04660784324862f2c1e1f143ee8dcf06ee408a049c00304821b4c00e8019244a183c4e489ad1962330c4c186bf10de024a027c091139226b44af89c7210200ac00186d304820064107801d16d22e4c50e86d908e22e9c35f867910de15bc91282cf0c1e18ac0cb81ab033a401c068810f0fde013c0668b8f078a124418b833704d60a241f3812d16f206e404e8dcc8123037401580030032007402480910066271c84092230da6090410780d91aee022c6c6890f2662110467f40d9aaf200cc4e3908124461b5caca89cd123627244d686dd0bce004c6a88ac102ae351c35f90a1093e065c0d5819d01b2401c6a680d10bd605940b48f710246049c14488e880270904369922524622034487801321822ce40c8409181ba006466485e7003a32c40018049005600cc4e688f7123627244d68579041e1b7466186bf0cce10dc43790a1197206cc0cb81ab093e436480380d901a232fc26989d902ca17ac4c380511ee2241c144809081bb00ac001801d1726272401989ad174e1afc56790a081b3141c3c286910c9a0fb47ff40bba44a17ac406929881272b3c31540638c1e4d3a015c00329b6117ca0181af2a2a04242f893af02fa0ef40ad40038006024c01580d90032018c0ee81212b8a02ea06cc02b0126000c090814701b202ee36c86c3003a02ec0f1402b80c6000c088806300061fec2f794d302da00aa051cd730132359a031c0030032024c0518063003a051c06e86d9024204ec248826b02ce24f209dcd4f1a2a12dc6ab40a3812600740518d77022b03ec6d440a3812600740518d1901f6349a051c0930d86000c0908019003a11b408a81df003a006400180930d8604842368115028e06fc36c81170bc2028c05dc92f126242044e4826b0dca12444ff40a38da21b0c07792c301761244051943b0cde369208bc6d90d8627a43738491139224c4077411582422e4c6588d71028e055c248820281df055c9618d508127000c00c8c4501de024c5ad81112b8a31e44918c62822317bc587409381de2d6c00c8c450db2316400181211902179c0498c7901ce5114a8340938032311436c80ef16b632042f3800302420074368856f034e024c63183c52b2a3e5484085eb138e0a1437440938da248c44068877012617ac3178e0b029a489499893e081271b6463b82850f0a1ba44e389cd1396420447b88f504d6099c40f88a5091e07243da886518e2024c8be40ef8032311436c80030242051c631849104d642044e3928118f5028e2b782cf027500ae3eb88d11095000e00c801d000600ac36181d90146328c5c38d251a321b642ee811081470064001802b03b2018c08d801d03ba1b6407780e328923b1c4e885dd1cea35bc05680a319ee0aa408b40ef82362e94077811483bb018c08d8b6905320452031c01d00c6328c5c38d251a3234b436c8aeb1545018e03186d903ba2794a2441dd974a12dc5d640638d86018c5b489a3127250ca0ecc1dd00561b0c00c8003003a07646518b871a3234b436c85e70dce272449892c31a4d0766015800303b21b640f4944b081a51242f18d9b11c20d820f4c01d1726077e07d8ba683b300640018cc916d2179c12e402b80321b74001820f003a2d6c6358c59188a1b640ec811b18f21b042ee803f01ce3b5c3738c631d8e3b944e489cd024e257c4cd891b11ee00ac4218837105a17d41c795dd05ee3daa015cb5b18f2039c7728ed708e22974640860d0f7e09bc145850702d21c7476e881f10360cec2c5831b00560244455875722362404770886b11d507660ee8019188a0074635800316b632040e285e70db218043738c631396203491888f523e221dc2f58c77050a1e1445281d390de31ea0d3cc5918d60f2462781e92a6504564688ee4820b5a343c285850a6218f42758869114903b605483a106560b0ca3683272d8a0452074c6c30d823232001c2570005036600c801d037d000e00c81d90006037436c80d918f636a469384b71b39036633c80d881bb31146518cc91982292465740d9800607640e281050032) (q (ReplayFast.packedGroup 6 0x10b40f288070849018e24886d900060d3c63c9507138e420413489c9135a1b042ed89e9025e04b452e820f02b20754337844118f6313c00b8111075a029c0d58c77037217dc751402bad12311464086d9005631e4a8389c7210231ac001806302ae016c0a68491093e09a40e4808e81270724048c49f011f4c2416e81770379018e1cd84a300c6564c07b821d0fbe0d14abd408d8cce06ca045c6c5042d022636280ea80df199403740758be60232031c1030309017601b82ca80b718c41264055848a0a7a028c20f019d013e1f0805c807f0f84126401187c2004201bc20f038500d6251875a804f009c16b402d88d211ea015c34f0005006e04d8072803351b40a086ea802f1afc36b81011d81004e36c840c80074fb400c801b1946004c69286c1005a000c5c3803f2b8a3452001c0350036349c00c8ca30db2004c6928003002e00ac4d6855b1a4500d6016801b0032328c0098d250d82007468c80031a5210dc68e86d5091200d45c3803f00fa345201ac01b1a4e004c69286c1002e26b40fa402d803a006c68c8d270032328c36c80131a4a1b0469685db27a627244d68017170e00fc68a802d1a6610dc68e402d8036004c69286c10032328c69386d9003a346407c8d2d0bb64f4c4e489ad002e2e1c01f8d150006012436a89cb11ea21bc1208d2901be04440ff8d23032e401cb85923110ee4f8445286bb08821dfc2bb8cdb077a1c2200bc01300363494360801d1a32000ca0390c1032e034485080171a5200ac691401b809e004c00c820f003a5a7400d8dcf1306141c36c81450cf22e9c6b885dd007e1b9c4ff89c9139a257c48d88f7005a571401b402d8bba039c3df8641019a05a40b2828b00a2446a00dc01d0006006c00e80030092016c02a80132d3a013c00c820f00c61b6437289c9139a257c4cd891b006a141c01680e70bba01d40448da90f7e01a4066816902ca0a2c0474089803a004c02786d90dca27244cd89cd123601d423885dd01ce26b449889c721020064107886f1ab6133403c8091011634cc21b84fc80f321bc30a819d279501d62ee80e70dba35dc3df858d02ca152c591402dad3a1b6437289c91336271c8408b93175a11c486080d10a022e3c0168d330242250c5cd4035ad3a1b6437289cd11ee27244d686dd175e18347b88075006a02246ca403581ce1b6437289c9135a266c03c8035012611c4437819d1ab613240488d9a8127039c6bb8d6d0f7e56c203acb93174e2e8c43783ed0cf9018e6588b69199217743df8b230fce21b421b8cb880b7000c00e805b0037122436a801a80b7007410780190006004c02780550092018c283969d01ba1b944e688f7123627244cd807500b62e9c6d480e70bba1efc034858b0f0605a40b2808f824e446a02dc01d041e006402780132d3a0154001804900c6141c120807504761b5406e86e5139623d44e489ad1336271c4da90810066184404780e70bba016c238886f214206cc0cb81ab033a401cb85809101162c5c049857b134e114ca938123024e48c447788771326025e452923b2d29024e2c68569121902462ee80e70dca273448d89c912be1efc034826f02d2059418c827d024e23a202dc03f0bba039c37289cd123635dc05181570f7e01a40b4805b19d201ec048408f8daa00ccb4e8241003a2e4c5d6847110de42843df85db01b2065c2c68501200e15a45c7970b121901d606e86e5139a246c4e4895f196229fc5b48cc9198604ec23880e70bba1efc03481ab033a0c64049816880c717a424486d52d3a037437289c9135a271c84080330dba1a44031922300ea025c0478ba71b0e00fc07a40979746360c01f807d1a99023e26488d1208101d62f4969d0dca273447b86dd175e183472e8e5f206a01d46ca8da90f7e563203acf710dca273448d89c9135a184426489a7174635b42b684ff21420a240b48165033a09e2031ccb1197e044466140558026013c00c8cc10db2367494089c9135a000c24486d50026367400e8d6f10de5a74a0390c12a06065c0d780c900c5013e02780032af200ac6e7404f80ea004cb4e80030032007402494072182065c06884c100aa00ac02786d90dca27244cd89ad011e025c6b884371b0e0eec076c44119f1025e00b8d6d088233d41dd9736811f01e46d4808f1b2901e600b8d9b1ada1efc2ed886f13f5015600194072182130404b80130bd201d4b4e8019003a037437289c9139a26b447b80ed00aa01e207ac07d1aa101e6a038197021e01e2076c003280e065c03a80132d3a0074076810900f335b46cb90a11b2901d60018013003200746608d6f0db201e4024940728ce4304015819701ea13046c984410b1e33dc03a83bb086e36120a0c8772821018e031862a811f1b042ea86e1139a23dc4964075803a35bc6ce886f1b9e5a746d182930f0a1b844e489cb135a23d49e588a50c1e21dc21b866300ea361202ac60900aa13ec047856081db1b0400c80dd00060074a039467218255e40d780d1028236a46b8806908e233e42808d51086e08740768d868283007400c8003280e065c86084c101a2004c2f4957909121b5405480dd028e056c2e985db0282015412c84fb0782173c2af8561086e0dd411382fd085a36320adc6c10dc227244cd89ad10de42843158dad0d5211aa0a3c6c11aee1efc2ed93d31392266c2c685690bee) (ReplayFast.packedGroup 6 0xe5c67c409b80062fe4a258bce81234fb404882e100062fe45ef8b43179e300436c88fe81230f849f680330cde0714026c05d2c52272449881712d420132047d0ad0001022600e800317ee30445ee8f8b1681020e016841a81031dbc2164069ad5e3492031d6bb2c5d017e2f385dd19a501761f080a510de330a02dc489043101360778c6280734f74a03402f875e005a015c00500bd005e002809f002e41fc0048037007200bc002809f002e41fc02e802b006e58a44e390812446302c5e680fb183500be002809f002e41fc0048037005e00e66098bd701f630ca017c005013e005c83f8037005e30445e980fb185900be0178037000a005c83f805d2c52273447b89c91262235423e80c30072176c0268547056d013600282ff002d00e604f8037032a2f6c07d8c34802f001401b8c1f00561b640178c2704c604e4a8389c72102020400b8c010b5a2fe4360866f00d202d45f54017806e00140158139183e1b640178c272a0e271c84089cd11ee27244af809f181a176c3608a3d0476124418e89e904d204b409781d5002e2fe423883170f7e342c19c8039114e0f3c4844017800a19bc04f8c0d184203ec00b8bcf032e1cd2017c0050012017a015c02b20fe0014b44803700122f9436b8be1013e2f745e3802f17ce541c4e4893125862f8a017c3410057001401b968917bd006e027807317b90016001800500360e6c0bd401b800612ec01781570036124401580050d86000c026803f0cde0264b14943b067e273409081c911ee018c1da83ad0bee4dfc001834f0106016c6c28cef0bb642bc9c987e70f6a08fa031c02b0d86006c026803f005e055c248866f067e07540e4943b025a04bc0908099000600142fb80a902fe042c1ce86c3007e58a44e4893101a204849bf89cd11ee266c4e3866f02ae000c041805b1b0a2b946c385db063a0544044887910fa239c0dd817880b7127c069404d800a17dc00d802f02ae02a4001804d076a0eb402d8d7319d21a34ae981931ae221fc33c822080b7124401586c3000619bcb14943b067e271c4e489cd025e04b40ea8ad71aee24c447b834f1ae235bc2ed831d02a20224685878310f2242a026c49100560014361804d1ae635c433c943b02860cfa026c49100c600142fb86d9005602a43618003041e19bc04c962928760cfc4e489cd024204bc09681d5126223dc0bf810b1ade2b5c6bb85db1ae21844044804d11ca25bc223401b800612ec00285f7005e000c00d80a900b60ed41d6808f007e10c465a408f8006006c01586c304721b5cb1489c9139a32c46648c99135a23dc23f834f1982176c9c98cc30c220a74046834910ca065c200969e80b700142fb802f0006006c054802b0d86018c6588cc908fe00fc36b866f2c5227244e6893111ee0d3c66085db198618440268c992a160b6c0c6878f10e22654078404d84721e1c9c9901b20320a742a7900e805f0014054802b0d86000c02686d90bee016c248808f0762060c0178180811f000c026805b0922023c1d6802b01f603b2047c0050bee00ac07d80a900060e746d4808f069e3672047c6d90d86176ca8389e913920484498814b02fd016e00184bb005603ec6a8404d800612ecb448187005500be09080d104d6476c494400580064ec40024011917e197a002c0030976018c0158011000a1b0c001802f02ae12445788d9b1ada013433780992c520d3ca1d833f1b06271c4e489cd1b2604bc09681c903aa127c49888f72612365443b8150805f00ac00280fb1b29004600184bb000a000c008801b197d0046002802b01f65a24665400580064ec400184bb00c600141f0804d00b60044015866d139a265c34086c300061b74017809909220cfc0e480830bc21e140478ae5069e36146c3857f019a14c2047c47f093e0f4c9848691111606f438895a30f32398a041c0911b1900be015866d139623d44e4893100060f8400d86810d8633243c2802f19722204452969f10ca09ea017c00307c2006c66487850d021b746618691069e330425484c91c7640f404187a0800b018c340802b0d86000c24380a7011e1b6437289cd1396265c47b88f5000a055c6bb8d67014612442f087852ed20954a1d834f039221940908d6f2d1a1ed445e88b70d5e35c4264853109d207dcb08400580561a0403180a7011e1b0c36c86e5139623d44e688f7132e272449889c70006083c0ac89292c4e00bc0cc80cf0bc20d3c06c849128760cfc0978437017a06640178ae51b0a0694002831d013503665608d47091e0b44bb440cf822a00aa053c003090e018c340802b0d86023c36c86e5139227344d6899711ee029c0ab8d7715ae12442f08785067e0d3c0e48d6f1ae25a3426487b50a6213a40668d7310da44640fb860f0d5e317c31340cd8d861244a1d812d025e0cfc36c86e5139a23dc4e48931138e075431e8150814f00ac36186810db21b944e588f5139a23dc4cb89c91262271c2048003041e03ec4949627005e06641a78da91aa2367458085e10922036c18e8117067e04bc0d2800501370414203408fad1206b40154063873a000a015c003073a000c25d8003270a00acb448c450db2320400184872762318c248834f18f21b042ed950713d2271c4e58121210223d413481c900c631f41fa842318ee1e140e9844104aa22946278c7110ee0eb424f886d27de)))) (q (q (ReplayFast.packedGroup 6 0xc36e866f11a23f6417881368013000c0098009281e01ca004c009000a000c9f680cb0055002600495c5000500260098157000623440048277006e0222004c0b90dae000c00980532b8a19bc35e81570dca271c840801327da2e4ca9c8cb080070034001801d2ad6000c00e809f00120034251959300364fb400280b905c20c7c6c6802d0052128cac99231101a09cc0134029803a02e4b18802901d258a2016c9c72102488c66440298fc613d2004c003001a0074ab5800d000600742519593013e006c18f80090fc642c427a82d501ee21c40fd839709460b92004c003003a027c9f680050012003405c802d003a128cac9809f00364fb400282e1246220340138121005100b636b96292a0e1c82014c09f000a007405c82e1139a246c0148cc1188a2da42ee80e502c900a64e48931138e4204911814d2a4e2e6c04a8d84804f0c7c23f839521d61de4ad286b90f71006e23f820503620f4c95093bd05410026001801d001a09042519593013e072c00282e108fe58c41398008802f0904368923127c64892004d231101a020a001c01327da0024658800d02aa004c9f680091962003401b8c0d2ad6000a004d3ed002635dc006802f0db2004c9f68b930bce002400d86852e52271c4e689cb2102246c47a975d1ace009c635840d1a320b8400b40278da2090486080d102ca22cc09080bb1ad9006e00993ed181a000c17080b901464dec33789cb11ea005e02a90b110ca1b44918880d0ade0f8c43b93e1217a1aec3a788a519d20bbc6fb4009a7da004c5c985e70db200dc0048d6f181a35cc3609507000627244e68931123619bc04b8c6b29a20394aed844902d2065c03d811c801b004c0ab807327da006c0028017009e32c460684910d0a009c006943b08f235ca013c01327da1afc6b8401b8026055c03993ed003601446bb8cb10e522e4a00dc029006a009c36186d7002601cc9f686d1005a006c6648b691962000c33796290bce0b543f190b1138e2734661886510e226d448d856f02ee184404682c5098e32e49e285b1110217ac068863f197e143c0b4402d806a009c361801302ae4fb40898b93003a00a485887e3006a004c9f68b9305aa21c404c8177058a2e6a014c035004e1b0cb1489cd11ee246c4e48931138e42049f6801300e600b40ab8089007e29fc5b48cc100be19bc07295db29c627643c18d0b005204940948cc3063a19bc498819b11ce054443c88ec807f00d436b801302ae4fb42488601244609a45c98093173500d600993ed007e02e40018c0c804f009c009815700e64fb401a8c81188a2d6c0e28600806b00d49f6804d00b900d6009803500350136009815727da54e484089c7080a35c483d801c804f004c0ab807327da009c6228b5b124631e2013c6d5002601cc0ab8089090a4fb400480dd01725a740139579005a271c4e489cd134226d44d6891b11ee013400d8a7f19862da46588cc10c22017c14b81b7063a1e0c6858cb904c2220403080d127821c34a7189d903b6075c092808b11dd013600993ed01325a845c98b43052e2e6a016cbad1992355c4f288f0804f002401984050dce2e9c2ee8d9c803348c4443888b101a12241208a25036a015416e90bd138a096c04182730e9e04343fc40138886004cb44801900264fb4013804d0172000c016404da7da07141f09629139224c40b885e70d4236a407d8c80804f4fb400c81c5004e02e40018bf916865a6c0c48bce804f004c35093ed0dae006433783e126f6272449881710136273448d8013004e42c43688631048615bc25e8a0701a24842013d3ed0cde0f849bd89c9126205c44e6891b135a07140268c7b1902297463c811100f2110483c812129c6277406b802680331cac009c443002600149f68019184600b402d801680334fb40098005003200b65e780fb1841006600293ed17be1b6400b84892eb6065c61086bf00fe4a02009c09100261b5424483e10032000c0794019a7da024400480332d3a58a44e489ad0cde004c36a848904820f840298a2500322f7c6618cc10276044421b8197088232fc65c9007193202b424f805904b61f1414d8313061e00b41a840198122004c00c93ed0daa014c4f28009006619bc02b8097891209040da9231101a283c0414057a7da5a7433796a101321b5402989e52c52272c47a89c9135a271c4da8d4f1a8e30046a8849f10de184404681ff02221104266819719c2401c068805910ee2294b4a875900ae276202cc1e5051a07bca154019a7da0024019866f01ba1b545a18b69143a2e9400180990d82014c5cd9629175a127c4e389c9139642044d688f5174e21bc03c811108822e8c5bc80ad00b22e3c1cb801880b3023426686110d8258a44e588f5138e26d484085db0cde124418e95272716016409688ef1326025c43c887d0375024600983e120f61b5412080031386501c0c7922480bb2d0c01ad07b0005004e1f093ed0026002406e8033006a19bcb4e805d2c5227244988171013601340a68441101a42f4627404d81f62a8c6ce400980120b84001403580260f849f680330cde5a740264013a7da024401a95c505c2000c5fc8bdf16862f3c0098c26806b02441f093ed01ba00cc33781c500ba58a44e389c9210224c40b8809b090e058c3f180a5029a110462783970069029618f847301f60944068844106be) (q (ReplayFast.packedGroup 6 0x3f0c0af8efe803b00744194083810e0062026c22f009900be0178567003101fe2eb801880a700640cf8fb280871d248a1403fa14644ba014d6931685008626480198032014c4698d950042020c6b64021803201fc6c980530d9a234c014803f009e21c412584830946127c25288bb1a9a008465f8fe91b2e09b46cd8a490086348a041c019005200fc21b83dd004244646cb407f80321134029401982de0d0400c40738ade17b44069231081e17340a994fa805301fc03980291b36020c89c88b0810701fc0148d9b017e01ca03fc23d00e700a400b834100a500a60148053101e006646a80188053234c9eb91390b49006e2f68029229a006ca80405daa7e000a02ac05d20da0154838405d80ba224444e906a80bb41bc449906680ab225c834404d80aa000a01fc04d02de31da004d361281a0022010c05d02de360a00cc073004200fa002d3ed0009005e00c801680fb110c01c401980320084016406f894a01f2034c06f00d2038c63c407d8d3e421403082432a5e047c328865722d616e4bb0406f81ca039c0554061a7da005a006d41d0019017e7b38ec504223d2202cc6af0ded015e99096b880ab04c402a8211043e3d4a02ace89042a39ea028c6b10ded0116022816f1b4500b60168bac8087010c4ca404f8d9a52f2024c6cd295d00b60b78060805317b4365815d29c9006eb5d8704802f0084002c07d00aa01bc848806f0052001402780510036017c02b8059002e22340168023058600049618049113624bc248812b211a4204351826a80b300a4002804f00a201641ee802280df01bc014c02900bd01f622180510052008402f407985c6231a03bc45d1df100e601c8d768007000c08340738006053a037c0030d4d01860018bc480bf000c5d5405d8006363a02dc00319ad01660018daa80af000c663405580063092029c0031b3101460018d74809f000c63f404d80063212024c0031aa901160018dbc807f000c5d94039800605bc6c0403784021382009c08f002500d674882111e4d00ae36790970019009e03585048043000c022401d9b6a00840004015800617ec02240139faa00fc7ee400d8026001600a800d000a0304a03822b044a00dc3e2801d106200ac894401d8f8a009c01a400d802a003400280c104821b5486087c500720124a129455265600742d44049807200543e290c1001a00140609273009244a441885a921765cb438c90e32549012600a87c5000a030443a861b10ae012402681e70cbd013600a87c5007251542d4883d24e6003486084890daa1164a8180c90b99012600a803928aa16a441f883d0f8a21d442b879f1156519c2729407035e003402490c1000a03041138309009e1fbc03b81f0807300543e284890daa0014060868d00725094a2a932b009900e600280c1002a1f1400688d1007244a400280c10d1a501c0d79467218208d424b81e705b203249098bf280731a34995887506f626c200bc1f303f90056a0380050182005ca1293c70e8e005411582250055005600280c1001a005ca1293c70e8e4cac01c90c10daa090400a801daf065dec22c80c90575005600182bf059a053ca028014802f000ca038017044a08ac00680050182234400d801d0d4d005e01c9407035e003400b404fa182122436a824108b2540c0649426802f0124244824111a2006c1878017078a43d41bc82c306fa07e2026c133136221d201fc897000100e600280c10d1a501c0d794672182125c06480fd269e17a400d80ad046a19542b140378f8a509424486d5000a03041209455265604cca1e9378802b00545d940358b5242ec210402f81c201bc01782a50a4240f2017c52d2e0100b60018d7510de369a015c8750c36215c32f4027815a13ca00ec88d01aa0f14815401b800605ca00bc309066a0c4a006d07f0013004c0018009000a030469986a68013000c35380030746501c0d790c1051a1b5400280c1111a127c4ad8059056234041e38f98800b002413a8003001a5034042800d281a00140048017027a1352002c003001a50342408009063e05240028085002f0f8400e8026801b004c00495c5000600345cc80170033000cbb54017800635d4006c01700120e9c00480170c620904488800c802f00640158009094618c4a0395c5002e006a015c0490012122436a807d0c6248c401580031a5636bc1e48cfd0f963fea015d231110e1b5412093310c3e1aec2bb857510260b143e287088033006400481cb007248c200cc0090c62571400c400980125034009402980060212013c0031779008e0018da6801300249f68003283a35d200ec01d000602145b98fe9173d00760018d691fd232da00dd0c109121b5412080ae80131cac004401391a6004a004d07f0012000c1f081352a2a41ec38a90c1280e01241e280fd035e008c21b84411b164e3c67e4013a84a4f1c3a386d504825024a2a932b10ea0a9c89185b7118d00369c8801a801300241a083a32182519cb858119018e03240b5800c80130024009801b91aa0b32009c0092182519cb858119018e032400688d30599003624486d50c62090400986bb093e0a8a004c0092722003400981610bd2234c7d984370afd004e00183e4801b000c86080d1038e331c36d80031b4236bc6aa85df094d00269c880031756071c21b8b9a800b090435b40038012007404f80050172) (ReplayFast.packedGroup 6 0x3ed407d8fc282073ac404a9044817b3f347f080bd012a3ecc1cc8e908097521c02540718ade01c40ae40f1802a0c1c05b40ebaab2056a074c09b022d034e2cb94ca819f495c08b40b19d16029c742405b819e016c05880a91d89033e831904b016a3afa058c0a700b502660818099017e3a12025c123220e012c2cf859326521aec38980b1031e050430f40cb8262000a058c04b031e280cb8340a5826203c42b7809b2642021a051c131113d0136098922b220e013204fc64702d9021e08c816d008e1394389870f1076187a03dc12702a5017e2a892bc806313a40188f311e6a029402f810122863cca018c4e9016e0b7c18382fb06023ca479f8f2b014a01ec3b28f43236a01049768f472ab23c3439d83ef25ca254c87e9313052200c41968ecb02b6536203dc07b014e02f479b407b9e76026479c405f9e5a0264797405ba0a2025475c40598eda008a027c04f1e3901463b48022809f3c5c04f8f14805f03ac0899067019a410200ccfbf0032027c05a8eb080333b140519044802701ec2c8809500bd0046008812702910046a6580d30022008c067876d010d0046a6580e9002216f402d401181a622ac0748019002a00b4a65801300b20144017806b016210bc32c80110b99004e00c80032996031c02780131f9e0334744401381d216d4a6580cb02e622ac03594fb0025032e7018e0f0196384a074d4cb01a10066a6580d101d2532c00c814e81d322ac0bd842f0025034ea65883101a6059a070c4bf225d033e09388ab0e7e42ec0704019819e006407440cf824e03a404b80cd009d00667e780191f5502ae0558097016a3eda058c0b70162033c0508003018e41744489054810f021c0bb417b8282051a08ac76d0216008a071cd2d01c63202067c115019e024c05e903e82f3008c088842082ef3ea47db80991f810186310806082e75d840304171a1ae018207cc0f900c1034e069806081b30364030405d80ba0182039c07300c1023604680608037006c030416fa74e0182044c08900c105b6916806080b30164030405180a20182015c02b00c105ae51b806080eb01d403041698ca601820b3d39b00c10596454806082c7236403041618c1601820afc54900c10576207806082b70b9c0304159a77e01820abcf6300c10556a7f806082a754fc03041518c0a01820a7cead00c10536b928060829754040304149a81201820a3d3a500c105168c58060828743a403041418d16018209ec68900c104ee34780608273234c030413791b6018209ac5ff00c104ce2f98060826317b4030412f8dfa0182096c6f900c104a637a8060824f1bcc03041258dde0182091c6ed00c104863678060823f1b34030409b8d960182043c0871f6a026c7d34087814a021c7d2411d9d660182076c0ed00c10466a728060822f1bec030402d819200b4002407f926e0182027c8a300c1008e08087988013008c366800911a633aa004c015174e008c9cb8da9009e41ec6ce80290012308424381c70ca6181c6c3848b1aa2073409582651282246ca648716809f00a401193971b5200545d384870d9a31ec02788d30c0e367445d8d510bbe1ed414a402d80fe03240164115a0c240e4065905a810304040404113812e006482240eb81d63b0a040c11101021e62088c101217500160028ba4821f3d7c31c9052821b2fd4904408f894a023a002c16f0009042e2fc80608213040493940c9818603240224105820a3e9a083d3230d29041674380a31f69040e74180a91f490406030873f0e82234c94340f981de1bcc06840dd81f2037474180bd1d15037604a8fab017e0372024c8650091035621780d481fb3a447d980a31f7d03ee05a8e8681f3037474340ab9d1202ac74240f7a0ce025482f40f581ea410482f80bf1d8503d607a903b01763ac207ac08700323afa074ce8b01d23a22079cfcd017e3a4206bcfb31f9a02647df40d381a61bc402dc0d700b503be07780f31f5602647dc40f3817a029c7d240f18ade5baa077cfb51f4e027c7e140ed91a6017200bc003089a005a075cec501963ac2074c0cb1d05039e7618ec501563ae2070c001112a226c7ea40dd9f8603347d340db81b6037206fd549217503767418e8b013e3a1206dc0db1f56028c7dc40db816a03347d240d5942a10b202dcfab01aa3f3a014c0291985013e4698162805305bc02d402180422e94226800480430014014808900421224241848716b62e4c1c58b8680431b14002802901121844334804f06ce15242528b9b16d253e44db9409135a17cc01086268053001446991190d9a1be4002868b0051013e432886f009e2e4a06cc5f314d103460688fb91f9e026c7d540d781ae02f40658fc081af3ea40498fa681ab021c7e140d39fb23ecc0658fe081a3034405580cb1f4903467db809f1f51033e821808720c900662928018819b149c00c40cb8a460062064c5d90031031e34380188187179400c40bf8a42006205ec51f003102ee2958018817319cc00c40b58a360062057c519003102ae28b80188153145400c40a78a260062052c5110031028e2878018813f143400c409b8a16006204cc5090031025e2978018812b14b400c40938a520062048c785003100ae0ac802a80930124030404f809e0182047c24b00c1023636791b9007a280a045c015006502260b78032810f147400c40859d16))) (q (ReplayFast.packedGroup 6 0xd605680351dc9009612480ff026e013c048802501023b92027c09d1fc1012e124800501fe04e47724035813e3b5a004c0530011006e04180ad1d0d00269f68057090e092409c8149003600d40b787cf0fbe01e40a3804b000e5254001800901660684027407982c204e408f85bb0b6a01e204fc0030106031c0938ed91d12027c0ba4097824e3c6a042c15b023a04c40238097010a169c04880b7014902c602c80b0816f371c041801680630564018401b82b2006a013c1592275005600a8026807f005401f40b5802a038202cc15900b102ce00a810c80430564071802080a30564028402382b2008a057c01506b102b60ac80c90041005e0ac801680fb056403e4063802a018a055c0c30041021604280208107020c0104089802a0222054d4ed0041029e00a962e8147056408840a182b24d0204fc015260d026600a9518812f39dc0104095a1b60082049d4a50041023600a80b6810f04ac010408181ca008203dc5df004101ce0ac8da880e30564649403b82b200ea035c159199101a60ac8c8080cb0564634404582b23132012c1590089002e0108015004a002c8974021a7da0054010405b8cca053406340578266052202ac4a502d100be00a802d026215bc003809b02da4c84a1380732c4600ba029c131029100860108ba6809b00540e8404b81b602aa024c13101f5011e0ac8098808304d47fe403d8262453201dc0c1192900e60ac8cfe806b047cbc6403390b24cb2015c1590f4100969f6802a801b00549f6800c800b00540348025000900c6aad862b009200e2017c131027a03ea00fc1211405007602380c4803348c46314013803a083c00f8031002a0064009802f007a2664029402f805e3d6200fcf59003e00bc00ec03100260074065401f8026007c0788fa28063004c00e805d002a004c00c8f59025e035c0359209005f084c7934019802600640a892bc8033004c040802f002601041c380191eb200cc15e82131e7a029c0184033aab2015a017d107002601041c380ea8033004c020813109c1004e0178007002600cc009810b0032046c7f04019805e004c09180070cca1dfc01a80191bb6041a01ac0cd02c900ce025803300f6000a019c0351eb1004e01780330efe016c74880070efe033404a903b1cc200ec00380128077027c34a403380663b140748f8101e63ac2019cfcd006600ec05f8fb2807703a47c04033817e00bc00381030066004e0019107002500ce01780070d2a39c404f805a805f00bc07a80330076013483180bb1d89013604b80931d7d00ee07a803301ee3b0a019c12901363e02017c033005e0154833803b1d8602d4026904e80ab00cc02a806501ce025c057905080cb01340174055806600bc01dc0a300a900ce019810b002a01940388089007604448354071821605e2032c033021600547ac863702f20222019c10b002a04540bc93ed00660444043403b8c7a18d47b2400b801600ec046405f800e051a02bc15b000500de0d181a9178d00b60038694804f2fd4903401f844a007200dc1390179001e09d800702b2014402c815d1f02006c04c812701f9001e0038027028216ec093801e804f001c093801b0276009c7484007805a04ec00d814100ae037431980071c1602546e3402d8276056400d81411f8600540168e1300ae001c06e401b8452006a00fcad5024e048c2da85bb003d009e7f080b51f7d007e463801f1299007600e801b023e053200ec01d02f62854217842d02b2005400d811d005a0204008806b2416284c0009231004e3f047a996191f0a16f420b85351a95009e0bd801527da02e4019401d82b2009c088801500364fb4330801d0065009e040801b023a00dc07c401b802a4fb40068081024a049c09d8141239201c4013805f00820e64021932502b6058c00d815d2b4202a40329175072e0e249674071824e04ec0a093ed02b20424933811100e200b406940278276020407c813b028200548e4808102b2009c035920b015a02848f580cf005a02ca067c13b024a049c0a5912702da01cc8ba40b3810204ec0a08112815b01ac09d8141002a02040ac80b30076050c0168112810f043c8274081a1be0054043809b23924fb40ac808102f600cc067812f01a216ec00e80ad01b20412068c17b0102472404380cf025e08c409993fb2c4a01acb0840cf8136056409d812300be033a043c159010205ec0968145022e588406888c715aa4944aa4808681a316ec07740ad8ab21dac080879c810f450c09d8052810305ec05680df01aa037c0ac80ad0102021c11880d126361e8a06fc08727da00cc0568159025a026c95e811901be10bc0684119825e231c2dd801c810f02b404381190b7610bc4634119815a021c04e80ef8232014a04ec1590179021e0568159013a021c07780bd82220144463409d813a02b450980bc819f02643d0962501de009c3b980ce8237008c3b680fc823304c402f4113824e499c21784dd1f85026604c805901b9036e02b947f01b5041695e80d0815702ac7458fcf015e3ee2060c015018100960128b5a81ff005408d405780ae044a07dc0b102b6057402b8fc301f6439204cc0990209034e0a08033045204fa058c15302120572054c0650ade026c2d7801b01fe204c8ba408782a6017a02bc0b1015202547dc40078136021c2d193ab01a6002c00380568227) (q (ReplayFast.packedGroup 4 0x2e0058e90801b008c3b780a30056004c74880b5007e019c0788305093a10a4053807680130004004805500d5002609c800100e6068433f82490042288c4998445007226bc363806b00621844045802700fa0ae452d94f102e20b0cac440018012007400b8019003e501c006918d0ade01040e786310482098c007816d031e00cc9f08f55112a0002007d17b001e13ec0ad401fa80e098c00c8631005a009400684bf009a062c00f402d803204cc2428631001a09041318025040e12fc8bd935522ee01b47fb807f06860252012c1cf02723d6200cc12102d6030200bc0090272003402e400b9d0e049c74440098016002400b802500ae0224063801b0146014404180ab0db602a449d8018804b01d400ec01d0015006e048801b1fc100760488139009d006e0488fcf024e007200bc05f01d9002e005805f002d002e004800b003601a41078263142204dc0aa964d00ea01940638013010e194404c8f08803701a401d8675039e28440aa806510ee1244ae080708017015c090805b0482098c041800b1d223a24093802f0035002e00581390025007604880ab1f850026004824900ae009400e802d023a009200ec11d0ade026c1678131000e00f4023804900b2140c99080851b8e382c00e8092807b026c031803d0086050a012c0250095) (ReplayFast.packedGroup 3 0xa3800700a6000c9f680050906023c0af800113e100160008053000a083c03080290cfe002462381c1008a310403d80371e32025c79340098482014c08f813902ae4f1ca2a932b014226541539123118e16dc08b400580ae003c0458675001202ac041800b0012003c04586750036083c004800f011619d404180b1011a0924057801b01e20c140068249002200d41ae8004801b092400d8035001a0012007c00900ea031c00d8075001e0164028806e801f000400480750106031c0488249041e00a40d08013002a003c0788f1c802702ac005400f802a3c4a002c2490009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37193 : (runProg 6 (evenMask 217) (s37193,get4 s37193 0) p37193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h28 h32 h60 h64 h80 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s37193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R u103 Z2827 103) 127),(R Z7571 u24 24),(R u1 Z3 1)⟩,⟨Z558,Z3840,Z558,Z558⟩,⟨(R Z1356 u92 92),(R Z4968 u32 32),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2068,(R (R (R Z6303 u16 16) u24 24) u80 80),Z2068,Z2068⟩⟩,⟨⟨Z148,(R u60 Z3009 60),Z148,Z148⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4210 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R Z5144 u32 32),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u60 Z2259 60),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z284,Z3352,Z284,Z284⟩,⟨Z1027,(R (R Z4525 u32 32) u106 106),Z1027,Z1027⟩,⟨(R u103 Z1808 103),Z5377,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2492 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3633,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1184,Z4799,Z1184,Z1184⟩,⟨Z1937,Z5643,Z1937,Z1937⟩,⟨(R u60 Z2633 60),(R (R Z7414 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2867,(R Z7668 u24 24),(R u65 Z32 65)⟩,⟨(R u28 Z581 28),(R Z4007 u32 32),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1403,(R (R Z5005 u32 32) u106 106),Z1403,Z1403⟩,⟨Z2150,(R (R Z6343 u16 16) u80 80),Z2150,Z2150⟩⟩,⟨⟨Z181,(R u60 (R u28 Z3068 28) 60),Z181,Z181⟩,⟨Z926,(R Z4270 u32 32),Z926,Z926⟩,⟨(R u93 Z1593 93),Z5210,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2300 45),(R Z6820 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z300,Z3408,Z300,Z300⟩,⟨(R u93 Z1076 93),Z4556,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z5450,Z1831,Z1831⟩,⟨(R u113 Z2515 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z472,Z3677,Z472,Z472⟩,⟨Z1233,Z4845,Z1233,Z1233⟩,⟨Z1966,(R Z5720 u32 32),Z1966,Z1966⟩,⟨(R Z2679 u124 124),(R (R (R Z7432 u16 16) u24 24) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2885,(R Z7753 u64 64),(R u65 Z65 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4079 u32 32),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5060,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨Z2211,Z6547,Z2211,Z2211⟩⟩,⟨⟨(R u1 Z207 1),(R u127 Z3244 127),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z962,(R Z4377 u32 32),Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5259 u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2331 45),Z6863,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u103 Z333 103),Z3464,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1122,Z4738,Z1122,Z1122⟩,⟨Z1850,Z5512,Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z7271 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z508 u106 106),Z3737,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1249,Z4889,Z1249,Z1249⟩,⟨(R u103 Z2015 103),(R Z5839 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2753,(R (R Z7461 u16 16) u80 80),Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u113 Z2939 113),Z7805,(R u1 Z103 1)⟩,⟨Z722,(R Z4147 u32 32),Z722,Z722⟩,⟨(R u93 Z1487 93),Z5102,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2240 u111 111),(R Z6626 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z260,(R u126 Z3306 126),Z260,Z260⟩,⟨(R u28 Z991 28),Z4451,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1760 u106 106),(R Z5329 u32 32),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2456 u64 64),(R (R Z6943 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z366,Z3530,Z366,Z366⟩,⟨Z1146,Z4762,Z1146,Z1146⟩,⟨Z1867,(R Z5567 u106 106),Z1867,Z1867⟩,⟨(R u49 Z2589 49),(R Z7376 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z536,Z3794,Z536,Z536⟩,⟨Z1307,Z4928,Z1307,Z1307⟩,⟨Z2047,(R Z6055 u24 24),Z2047,Z2047⟩,⟨Z2779,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2779,Z2779⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z2831 127),Z7591,(R u65 Z20 65)⟩,⟨Z562,Z3856,Z562,Z562⟩,⟨Z1360,Z4974,Z1360,Z1360⟩,⟨Z2075,(R (R Z6315 u16 16) u80 80),Z2075,Z2075⟩⟩,⟨⟨Z161,(R u127 Z3042 127),Z161,Z161⟩,⟨Z894,Z4216,Z894,Z894⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5159,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2273,(R (R Z6786 u16 16) u80 80),Z2273,Z2273⟩⟩,⟨⟨Z288,Z3361,Z288,Z288⟩,⟨(R Z1036 u92 92),(R Z4529 u32 32),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1819,Z5385,Z1819,Z1819⟩,⟨(R u49 Z2498 49),(R Z7157 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z429,Z3642,Z429,Z429⟩,⟨Z1193,(R Z4806 u106 106),Z1193,Z1193⟩,⟨Z1946,(R Z5657 u32 32),Z1946,Z1946⟩,⟨(R u60 Z2648 60),(R (R Z7418 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2872,(R Z7675 u24 24),(R u1 Z37 1)⟩,⟨Z600,Z4016,Z600,Z600⟩,⟨(R Z1408 u92 92),(R Z5014 u106 106),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2158,Z6378,Z2158,Z2158⟩⟩,⟨⟨Z185,(R u45 (R u29 Z3125 29) 45),Z185,Z185⟩,⟨Z930,Z4314,Z930,Z930⟩,⟨Z1647,Z5217,Z1647,Z1647⟩,⟨(R u45 Z2306 45),Z6839,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z306,Z3427,Z306,Z306⟩,⟨(R u93 Z1088 93),(R Z4596 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1835,(R Z5458 u32 32),Z1835,Z1835⟩,⟨(R u113 Z2519 113),Z7209,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z478,Z3691,Z478,Z478⟩,⟨Z1237,(R Z4853 u32 32),Z1237,Z1237⟩,⟨Z1971,(R (R Z5734 u32 32) u106 106),Z1971,Z1971⟩,⟨Z2705,(R (R Z7446 u16 16) u80 80),Z2705,Z2705⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2889,Z7770,(R u65 Z69 65)⟩,⟨Z671,(R Z4096 u106 106),Z671,Z671⟩,⟨(R u29 Z1468 29),(R Z5066 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2218,(R Z6567 u64 64),Z2218,Z2218⟩⟩,⟨⟨(R u65 Z227 65),(R u127 (R Z3259 u125 125) 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z970,Z4386,Z970,Z970⟩,⟨Z1723,(R Z5264 u32 32),Z1723,Z1723⟩,⟨(R u45 Z2338 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z340,Z3491,Z340,Z340⟩,⟨Z1128,(R Z4744 u106 106),Z1128,Z1128⟩,⟨Z1854,Z5527,Z1854,Z1854⟩,⟨(R u113 Z2554 113),(R Z7282 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z512,Z3759,Z512,Z512⟩,⟨Z1253,Z4905,Z1253,Z1253⟩,⟨(R (R u103 Z2024 103) u111 111),Z5974,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u126 Z2762 126),(R (R Z7465 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u60 Z2950 60),(R Z7831 u64 64),(R u65 Z117 65)⟩,⟨(R Z747 u16 16),(R Z4162 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),Z5111,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2245 60),Z6643,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z264,Z3320,Z264,Z264⟩,⟨(R u28 Z998 28),(R Z4471 u32 32),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1765,(R Z5341 u32 32),Z1765,Z1765⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6981 u24 24) u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3540,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1167,(R Z4773 u32 32),Z1167,Z1167⟩,⟨Z1871,Z5593,Z1871,Z1871⟩,⟨(R u113 Z2602 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z543,Z3810,Z543,Z543⟩,⟨Z1316,Z4937,Z1316,Z1316⟩,⟨(R Z2053 u39 39),(R (R Z6110 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2791,(R (R Z7483 u16 16) u80 80),Z2791,Z2791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2841,(R Z7645 u24 24),(R u65 Z24 65)⟩,⟨Z567,Z3866,Z567,Z567⟩,⟨(R u28 Z1369 28),Z4982,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u45 Z2084 45),(R (R Z6323 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨Z165,(R u60 Z3054 60),Z165,Z165⟩,⟨Z905,(R Z4228 u106 106),Z905,Z905⟩,⟨(R u29 Z1567 29),(R Z5173 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨Z292,Z3382,Z292,Z292⟩,⟨(R Z1040 u92 92),(R Z4534 u32 32),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1823,Z5408,Z1823,Z1823⟩,⟨(R u113 Z2507 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3649,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1198,Z4826,Z1198,Z1198⟩,⟨Z1950,Z5675,Z1950,Z1950⟩,⟨Z2666,(R (R (R Z7424 u16 16) u24 24) u80 80),Z2666,Z2666⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2877,Z7735,(R u1 Z41 1)⟩,⟨(R (R Z614 u80 80) u92 92),Z4036,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1412,Z5025,Z1412,Z1412⟩,⟨Z2189,(R Z6467 u24 24),Z2189,Z2189⟩⟩,⟨⟨Z189,(R u126 Z3199 126),Z189,Z189⟩,⟨Z934,Z4331,Z934,Z934⟩,⟨(R Z1656 u80 80),(R Z5236 u32 32),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2315 109),(R Z6847 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3452,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1102,(R Z4652 u106 106),Z1102,Z1102⟩,⟨Z1839,Z5475,Z1839,Z1839⟩,⟨(R u49 Z2525 49),(R Z7230 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z488,Z3712,Z488,Z488⟩,⟨Z1241,(R Z4861 u106 106),Z1241,Z1241⟩,⟨Z1975,Z5757,Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2893,(R Z7786 u64 64),(R u1 Z89 1)⟩,⟨(R Z695 u16 16),Z4128,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1474 29),Z5082,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2225,Z6578,Z2225,Z2225⟩⟩,⟨⟨Z247,(R u127 (R u126 Z3292 126) 127),Z247,Z247⟩,⟨Z980,Z4402,Z980,Z980⟩,⟨Z1734,Z5279,Z1734,Z1734⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6933 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u103 Z344 103),Z3498,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1135,Z4751,Z1135,Z1135⟩,⟨Z1859,(R (R Z5535 u32 32) u106 106),Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z522,Z3763,Z522,Z522⟩,⟨(R u29 Z1267 29),Z4911,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5995,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2770,(R (R Z7469 u16 16) u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u126 Z2979 126),(R Z7852 u64 64),(R u65 Z127 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4171,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1505 29),(R Z5127 u32 32),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2249,(R Z6670 u64 64),Z2249,Z2249⟩⟩,⟨⟨Z269,Z3327,Z269,Z269⟩,⟨Z1005,(R Z4513 u32 32),Z1005,Z1005⟩,⟨(R Z1788 u39 39),Z5353,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2475,(R Z7026 u64 64),Z2475,Z2475⟩⟩,⟨⟨Z389,Z3589,Z389,Z389⟩,⟨(R Z1172 u24 24),Z4778,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1905 109),(R (R Z5601 u32 32) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z547,Z3818,Z547,Z547⟩,⟨Z1327,(R Z4945 u106 106),Z1327,Z1327⟩,⟨(R u103 Z2060 103),(R Z6231 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z2862 u24 24) u64 64),(R Z7660 u24 24),(R u65 Z28 65)⟩,⟨Z574,Z3979,Z574,Z574⟩,⟨Z1386,Z4993,Z1386,Z1386⟩,⟨(R u45 Z2096 45),(R (R Z6333 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩⟩,⟨⟨Z173,(R u60 (R u28 Z3061 28) 60),Z173,Z173⟩,⟨Z920,Z4240,Z920,Z920⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5197 u32 32),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6806 u24 24),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨Z296,Z3393,Z296,Z296⟩,⟨(R u29 Z1050 29),(R Z4538 u32 32),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1827,(R Z5432 u32 32),Z1827,Z1827⟩,⟨(R u113 Z2511 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z465,Z3671,Z465,Z465⟩,⟨Z1229,Z4833,Z1229,Z1229⟩,⟨Z1957,(R Z5712 u32 32),Z1957,Z1957⟩,⟨(R Z2675 u124 124),(R (R (R Z7428 u16 16) u24 24) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2881,Z7745,(R u1 Z45 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4068,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u28 Z1421 28),Z5043,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨Z2199,Z6541,Z2199,Z2199⟩⟩,⟨⟨Z193,(R u126 (R Z3207 u125 125) 126),Z193,Z193⟩,⟨Z954,Z4351,Z954,Z954⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5247 u32 32),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2326 109),(R Z6855 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z329,Z3458,Z329,Z329⟩,⟨(R Z1117 u24 24),Z4674,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1846,Z5494,Z1846,Z1846⟩,⟨(R u49 Z2530 49),Z7251,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z499,Z3719,Z499,Z499⟩,⟨Z1245,Z4870,Z1245,Z1245⟩,⟨(R u103 Z2007 103),Z5802,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2744,(R (R Z7455 u16 16) u80 80),Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u113 Z2927 113),Z7799,(R u1 Z99 1)⟩,⟨(R Z718 u80 80),Z4139,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1483 29),(R Z5091 u32 32),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2235,Z6595,Z2235,Z2235⟩⟩,⟨⟨Z255,(R u127 Z3299 127),Z255,Z255⟩,⟨Z985,(R Z4426 u32 32),Z985,Z985⟩,⟨Z1751,Z5299,Z1751,Z1751⟩,⟨(R u45 Z2386 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z353,Z3505,Z353,Z353⟩,⟨Z1142,Z4756,Z1142,Z1142⟩,⟨Z1863,(R Z5552 u106 106),Z1863,Z1863⟩,⟨(R u49 Z2578 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z531,Z3773,Z531,Z531⟩,⟨(R u93 Z1292 93),Z4916,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,Z6022,Z2043,Z2043⟩,⟨(R u126 Z2775 126),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨Z139,(R u60 Z3002 60),Z139,Z139⟩,⟨(R u49 (R u1 Z840 1) 49),Z4192,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),(R Z5139 u32 32),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2254 60),(R (R Z6749 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z277,Z3337,Z277,Z277⟩,⟨Z1019,(R Z4517 u32 32),Z1019,Z1019⟩,⟨(R u103 Z1797 103),(R (R Z5366 u32 32) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7073 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z398,Z3596,Z398,Z398⟩,⟨Z1179,(R Z4788 u32 32),Z1179,Z1179⟩,⟨Z1924,(R Z5610 u106 106),Z1924,Z1924⟩,⟨(R u113 Z2616 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z554,Z3827,Z554,Z554⟩,⟨Z1351,(R Z4955 u32 32),Z1351,Z1351⟩,⟨(R u103 Z2064 103),(R (R Z6295 u16 16) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2819 103),(R Z7505 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z2828 127),(R Z7572 u24 24),(R u1 Z11 1)⟩,⟨Z559,Z3841,Z559,Z559⟩,⟨(R Z1357 u92 92),Z4969,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2069,(R (R Z6310 u16 16) u80 80),Z2069,Z2069⟩⟩,⟨⟨Z152,(R Z3025 u63 63),Z152,Z152⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4211 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5150 u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2260,(R (R Z6783 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z285,Z3353,Z285,Z285⟩,⟨Z1028,(R (R Z4526 u32 32) u106 106),Z1028,Z1028⟩,⟨(R u103 Z1809 103),Z5378,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2493 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3635,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1186,Z4800,Z1186,Z1186⟩,⟨Z1940,(R Z5653 u32 32),Z1940,Z1940⟩,⟨(R u60 Z2639 60),(R (R Z7415 u16 16) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2869,(R Z7669 u24 24),(R u65 Z34 65)⟩,⟨(R u28 Z585 28),(R Z4008 u32 32),(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1404,(R Z5006 u32 32),Z1404,Z1404⟩,⟨Z2151,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2151,Z2151⟩⟩,⟨⟨Z182,(R u60 (R u28 Z3072 28) 60),Z182,Z182⟩,⟨Z927,Z4274,Z927,Z927⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5211 u32 32),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2302 45),(R Z6821 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z302,Z3417,Z302,Z302⟩,⟨(R u93 Z1077 93),Z4568,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,(R Z5454 u32 32),Z1832,Z1832⟩,⟨(R u113 Z2516 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z475,Z3679,Z475,Z475⟩,⟨Z1234,(R Z4849 u32 32),Z1234,Z1234⟩,⟨Z1967,(R Z5721 u32 32),Z1967,Z1967⟩,⟨(R Z2680 u124 124),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2886,Z7756,(R u65 Z66 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4080 u32 32),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 (R u28 Z1429 28) 60),Z5061,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨Z2212,Z6559,Z2212,Z2212⟩⟩,⟨⟨Z218,(R u127 Z3246 127),Z218,Z218⟩,⟨Z967,(R Z4378 u32 32),Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5261 u32 32) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2333 45),(R Z6868 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z334,Z3467,Z334,Z334⟩,⟨Z1124,(R Z4740 u32 32),Z1124,Z1124⟩,⟨Z1851,(R Z5514 u106 106),Z1851,Z1851⟩,⟨(R u113 Z2551 113),Z7272,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z509 u106 106),Z3741,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1250,Z4890,Z1250,Z1250⟩,⟨(R u103 Z2016 103),Z5853,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2756 u62 62),(R (R Z7462 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z2942 u125 125),(R Z7807 u64 64),(R u1 Z104 1)⟩,⟨Z724,(R Z4148 u32 32),Z724,Z724⟩,⟨(R u93 Z1489 93),(R Z5104 u32 32),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2241 u111 111),Z6630,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z261,Z3317,Z261,Z261⟩,⟨Z992,Z4454,Z992,Z992⟩,⟨Z1761,Z5334,Z1761,Z1761⟩,⟨(R Z2457 u16 16),(R (R Z6944 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3531,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1147,Z4769,Z1147,Z1147⟩,⟨Z1868,Z5573,Z1868,Z1868⟩,⟨(R u49 Z2590 49),Z7381,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z539,Z3799,Z539,Z539⟩,⟨(R u28 Z1309 28),(R Z4930 u106 106),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2048,Z6062,Z2048,Z2048⟩,⟨(R u126 Z2780 126),(R (R Z7479 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u103 Z2832 103),(R Z7617 u64 64),(R u65 Z21 65)⟩,⟨Z563,Z3857,Z563,Z563⟩,⟨(R u28 Z1362 28),Z4979,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2076,(R (R Z6318 u16 16) u80 80),Z2076,Z2076⟩⟩,⟨⟨Z162,(R u127 Z3043 127),Z162,Z162⟩,⟨Z900,Z4219,Z900,Z900⟩,⟨Z1553,Z5160,Z1553,Z1553⟩,⟨Z2275,(R (R Z6787 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z289,Z3373,Z289,Z289⟩,⟨(R Z1037 u92 92),(R Z4530 u32 32),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1820,(R Z5398 u106 106),Z1820,Z1820⟩,⟨(R u49 Z2499 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3644,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1195,Z4807,Z1195,Z1195⟩,⟨Z1947,(R Z5658 u32 32),Z1947,Z1947⟩,⟨Z2651,(R (R Z7419 u16 16) u80 80),Z2651,Z2651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2873,(R Z7676 u24 24),(R u1 Z38 1)⟩,⟨Z606,(R Z4023 u106 106),Z606,Z606⟩,⟨(R Z1409 u92 92),Z5017,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2159,Z6426,Z2159,Z2159⟩⟩,⟨⟨Z186,(R u126 Z3195 126),Z186,Z186⟩,⟨Z931,(R Z4325 u32 32),Z931,Z931⟩,⟨(R (R Z1653 u80 80) u92 92),Z5218,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u45 Z2309 45),Z6840,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z308,Z3428,Z308,Z308⟩,⟨Z1091,Z4603,Z1091,Z1091⟩,⟨Z1836,(R Z5459 u32 32),Z1836,Z1836⟩,⟨(R u113 Z2521 113),Z7221,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z479,Z3707,Z479,Z479⟩,⟨Z1238,(R Z4854 u32 32),Z1238,Z1238⟩,⟨Z1972,(R Z5738 u32 32),Z1972,Z1972⟩,⟨(R u113 Z2708 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2890,(R Z7775 u64 64),(R u65 Z70 65)⟩,⟨(R Z692 u16 16),Z4100,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1469 29),Z5067,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2219,Z6571,Z2219,Z2219⟩⟩,⟨⟨(R u65 Z232 65),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z971,Z4388,Z971,Z971⟩,⟨Z1729,(R Z5270 u106 106),Z1729,Z1729⟩,⟨(R u109 Z2357 109),Z6911,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3493,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1131,Z4745,Z1131,Z1131⟩,⟨Z1855,Z5528,Z1855,Z1855⟩,⟨(R u113 Z2555 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z513,Z3760,Z513,Z513⟩,⟨Z1254,Z4908,Z1254,Z1254⟩,⟨(R (R u103 Z2025 103) u111 111),Z5978,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2764,(R (R Z7466 u16 16) u80 80),Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2956,(R Z7832 u64 64),(R u65 Z118 65)⟩,⟨(R Z748 u16 16),(R Z4163 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5116 u32 32),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2246,Z6647,Z2246,Z2246⟩⟩,⟨⟨Z265,Z3321,Z265,Z265⟩,⟨Z999,Z4478,Z999,Z999⟩,⟨Z1773,Z5347,Z1773,Z1773⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7015 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z380,Z3572,Z380,Z380⟩,⟨(R Z1169 u24 24),Z4774,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z1879 45),Z5594,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2603 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z544,Z3811,Z544,Z544⟩,⟨(R u28 Z1318 28),(R Z4941 u32 32),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R u103 Z2057 103),Z6146,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2794,(R (R Z7484 u16 16) u80 80),Z2794,Z2794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2843,(R Z7646 u24 24),(R u65 Z25 65)⟩,⟨(R u28 Z568 28),Z3868,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u28 Z1370 28),Z4985,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u45 Z2089 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩⟩,⟨⟨Z166,(R u60 Z3055 60),Z166,Z166⟩,⟨Z906,Z4232,Z906,Z906⟩,⟨(R u93 Z1580 93),(R Z5174 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6793,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨Z293,Z3384,Z293,Z293⟩,⟨(R Z1041 u92 92),(R Z4535 u32 32),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1824,Z5418,Z1824,Z1824⟩,⟨(R u113 Z2508 113),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3651,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1199,(R Z4827 u32 32),Z1199,Z1199⟩,⟨Z1951,(R Z5708 u32 32),Z1951,Z1951⟩,⟨Z2667,(R (R (R Z7425 u16 16) u24 24) u80 80),Z2667,Z2667⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2878,(R Z7740 u64 64),(R u1 Z42 1)⟩,⟨(R Z615 u92 92),Z4050,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u28 Z1415 28),(R Z5036 u106 106),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2191,Z6534,Z2191,Z2191⟩⟩,⟨⟨Z190,(R u126 Z3202 126),Z190,Z190⟩,⟨Z936,Z4334,Z936,Z936⟩,⟨(R (R Z1657 u80 80) u92 92),Z5238,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u109 Z2317 109),Z6848,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3454,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1112,(R Z4655 u106 106),Z1112,Z1112⟩,⟨Z1843,Z5476,Z1843,Z1843⟩,⟨(R u49 Z2526 49),(R Z7231 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z491,Z3715,Z491,Z491⟩,⟨Z1242,Z4863,Z1242,Z1242⟩,⟨Z1976,(R Z5770 u106 106),Z1976,Z1976⟩,⟨(R Z2731 u125 125),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u49 Z2895 49),(R Z7796 u64 64),(R u1 Z90 1)⟩,⟨Z696,Z4130,Z696,Z696⟩,⟨(R u29 Z1476 29),Z5083,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2229,Z6579,Z2229,Z2229⟩⟩,⟨⟨Z249,(R u127 (R u126 Z3293 126) 127),Z249,Z249⟩,⟨Z982,Z4403,Z982,Z982⟩,⟨Z1735,Z5281,Z1735,Z1735⟩,⟨(R u109 Z2364 109),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3500,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1137,Z4753,Z1137,Z1137⟩,⟨Z1860,(R Z5536 u32 32),Z1860,Z1860⟩,⟨Z2574,(R (R Z7300 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z524,Z3764,Z524,Z524⟩,⟨(R u93 Z1281 93),Z4912,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,Z6002,Z2030,Z2030⟩,⟨(R u126 Z2771 126),(R (R Z7470 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u126 Z2990 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4175,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1506 29),Z5133,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u60 Z2250 60),(R Z6707 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z270,Z3328,Z270,Z270⟩,⟨(R u28 Z1009 28),(R Z4514 u32 32),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1789,Z5358,Z1789,Z1789⟩,⟨Z2478,(R (R Z7053 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z391,Z3591,Z391,Z391⟩,⟨(R Z1173 u24 24),Z4779,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1906 109),(R Z5602 u32 32),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z548,Z3820,Z548,Z548⟩,⟨Z1341,Z4947,Z1341,Z1341⟩,⟨(R u103 Z2061 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u127 Z2815 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z2864 u24 24) u64 64),(R Z7661 u24 24),(R u65 Z29 65)⟩,⟨(R u28 Z575 28),Z3988,(R u28 Z575 28),(R u28 Z575 28)⟩,⟨Z1400,(R Z4995 u106 106),Z1400,Z1400⟩,⟨(R u109 Z2121 109),(R (R Z6335 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z174,(R u60 (R u28 Z3062 28) 60),Z174,Z174⟩,⟨Z922,Z4254,Z922,Z922⟩,⟨(R u93 Z1590 93),Z5202,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2297 45),Z6811,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z297,Z3395,Z297,Z297⟩,⟨(R u29 Z1051 29),(R Z4539 u32 32),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1828,Z5438,Z1828,Z1828⟩,⟨(R u113 Z2512 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z466,Z3672,Z466,Z466⟩,⟨Z1230,(R Z4838 u32 32),Z1230,Z1230⟩,⟨Z1961,(R Z5713 u32 32),Z1961,Z1961⟩,⟨(R Z2676 u124 124),(R (R (R Z7429 u16 16) u24 24) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2882,(R Z7747 u64 64),(R u65 Z62 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4070,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 (R u28 Z1422 28) 60),Z5047,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨Z2203,Z6542,Z2203,Z2203⟩⟩,⟨⟨Z194,(R u126 (R Z3208 u125 125) 126),Z194,Z194⟩,⟨Z957,Z4352,Z957,Z957⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5249,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6856,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R u103 Z330 103),Z3460,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1118 u24 24),Z4675,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1847,Z5499,Z1847,Z1847⟩,⟨(R u49 Z2531 49),Z7259,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z502,Z3724,Z502,Z502⟩,⟨Z1246,Z4872,Z1246,Z1246⟩,⟨(R u103 Z2009 103),Z5803,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2746,(R (R Z7457 u16 16) u80 80),Z2746,Z2746⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u113 Z2928 113),Z7800,(R u1 Z100 1)⟩,⟨(R Z719 u80 80),Z4142,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5095 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2236 u111 111),(R Z6599 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z256,(R u127 Z3300 127),Z256,Z256⟩,⟨Z986,(R Z4427 u32 32),Z986,Z986⟩,⟨Z1754,(R Z5316 u32 32),Z1754,Z1754⟩,⟨(R u45 Z2395 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z354,Z3506,Z354,Z354⟩,⟨Z1143,(R Z4757 u32 32),Z1143,Z1143⟩,⟨Z1864,Z5554,Z1864,Z1864⟩,⟨(R u49 Z2579 49),(R Z7320 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z532,Z3774,Z532,Z532⟩,⟨(R u93 Z1293 93),Z4917,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2044,(R Z6026 u64 64),Z2044,Z2044⟩,⟨Z2776,(R (R Z7475 u16 16) u80 80),Z2776,Z2776⟩⟩⟩,⟨⟨⟨Z141,(R u60 Z3003 60),Z141,Z141⟩,⟨(R u49 (R u1 Z846 1) 49),Z4198,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),(R (R Z5141 u32 32) u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2255,(R (R Z6764 u16 16) u80 80),Z2255,Z2255⟩⟩,⟨⟨Z281,Z3339,Z281,Z281⟩,⟨Z1021,(R Z4518 u32 32),Z1021,Z1021⟩,⟨(R u103 Z1798 103),(R Z5367 u32 32),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7074 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R Z400 u80 80),Z3613,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1180,Z4789,Z1180,Z1180⟩,⟨Z1930,Z5619,Z1930,Z1930⟩,⟨(R u113 Z2617 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z555,Z3829,Z555,Z555⟩,⟨Z1353,Z4961,Z1353,Z1353⟩,⟨(R u103 Z2065 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u127 (R u103 Z2821 103) 127),(R Z7506 u24 24),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u103 Z2829 103),(R Z7576 u24 24),(R u1 Z18 1)⟩,⟨Z560,Z3854,Z560,Z560⟩,⟨Z1358,(R Z4972 u106 106),Z1358,Z1358⟩,⟨Z2071,(R (R Z6311 u16 16) u80 80),Z2071,Z2071⟩⟩,⟨⟨Z158,(R u127 Z3037 127),Z158,Z158⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4212 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z5152,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u60 Z2261 60),(R (R Z6784 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z286,Z3357,Z286,Z286⟩,⟨Z1031,(R (R Z4527 u32 32) u106 106),Z1031,Z1031⟩,⟨Z1815,(R Z5383 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2494 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z406,Z3639,Z406,Z406⟩,⟨Z1187,Z4801,Z1187,Z1187⟩,⟨Z1943,(R Z5654 u32 32),Z1943,Z1943⟩,⟨(R u60 Z2645 60),(R (R Z7416 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩⟩,⟨⟨⟨Z35,Z2870,(R Z7671 u24 24),Z35⟩,⟨Z593,Z4012,Z593,Z593⟩,⟨Z1406,(R Z5007 u32 32),Z1406,Z1406⟩,⟨Z2156,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2156,Z2156⟩⟩,⟨⟨Z183,(R (R u60 Z3073 60) u64 64),Z183,Z183⟩,⟨Z928,Z4278,Z928,Z928⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5213,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2303 45),(R Z6822 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z303,Z3422,Z303,Z303⟩,⟨(R u93 Z1082 93),Z4576,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,(R Z5455 u32 32),Z1833,Z1833⟩,⟨(R u113 Z2517 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z476,Z3689,Z476,Z476⟩,⟨Z1235,(R Z4850 u32 32),Z1235,Z1235⟩,⟨Z1968,(R (R Z5732 u32 32) u106 106),Z1968,Z1968⟩,⟨Z2681,(R (R Z7444 u16 16) u80 80),Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2887,(R Z7758 u64 64),(R u65 Z67 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4094 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 (R u28 Z1433 28) 60),(R Z5062 u32 32),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨Z2214,Z6563,Z2214,Z2214⟩⟩,⟨⟨(R u65 Z221 65),(R u127 Z3255 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z968,(R Z4379 u32 32),Z968,Z968⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5262 u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2334 45),(R Z6873 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u103 Z335 103),Z3488,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1125,Z4741,Z1125,Z1125⟩,⟨Z1852,Z5517,Z1852,Z1852⟩,⟨(R u113 Z2552 113),(R Z7277 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3756,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1251,Z4894,Z1251,Z1251⟩,⟨(R u103 Z2019 103),(R (R Z5895 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2757,(R (R Z7463 u16 16) u80 80),Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2946,Z7820,(R u65 Z115 65)⟩,⟨(R Z745 u16 16),Z4154,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1490 93),Z5106,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2242,Z6631,Z2242,Z2242⟩⟩,⟨⟨Z262,Z3318,Z262,Z262⟩,⟨Z993,(R Z4469 u32 32),Z993,Z993⟩,⟨(R Z1762 u106 106),Z5335,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3533,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1148,Z4771,Z1148,Z1148⟩,⟨Z1869,Z5577,Z1869,Z1869⟩,⟨(R u49 Z2591 49),(R Z7382 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z541,Z3800,Z541,Z541⟩,⟨(R u28 Z1310 28),Z4931,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2049,Z6070,Z2049,Z2049⟩,⟨Z2783,(R (R Z7481 u16 16) u80 80),Z2783,Z2783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R u103 Z2833 103) 127),(R Z7643 u24 24),(R u65 Z22 65)⟩,⟨Z564,Z3860,Z564,Z564⟩,⟨(R u28 Z1365 28),(R Z4980 u32 32),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2082,(R (R Z6321 u16 16) u80 80),Z2082,Z2082⟩⟩,⟨⟨Z163,(R u127 Z3044 127),Z163,Z163⟩,⟨Z901,Z4220,Z901,Z901⟩,⟨(R u29 Z1564 29),Z5161,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2277,(R (R Z6789 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z290,Z3375,Z290,Z290⟩,⟨Z1038,(R Z4531 u32 32),Z1038,Z1038⟩,⟨Z1821,Z5403,Z1821,Z1821⟩,⟨(R u49 Z2505 49),Z7182,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3645,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1196,Z4813,Z1196,Z1196⟩,⟨Z1948,(R Z5659 u32 32),Z1948,Z1948⟩,⟨Z2660,(R (R Z7421 u16 16) u80 80),Z2660,Z2660⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2874,Z7733,(R u1 Z39 1)⟩,⟨(R (R Z612 u80 80) u92 92),Z4028,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1410 u92 92),(R Z5022 u106 106),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2160,Z6434,Z2160,Z2160⟩⟩,⟨⟨Z187,(R u126 Z3196 126),Z187,Z187⟩,⟨Z932,(R Z4326 u32 32),Z932,Z932⟩,⟨(R Z1654 u92 92),Z5222,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u45 Z2312 45),Z6841,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z314,Z3430,Z314,Z314⟩,⟨Z1095,Z4608,Z1095,Z1095⟩,⟨Z1837,(R Z5460 u32 32),Z1837,Z1837⟩,⟨Z2522,(R Z7228 u24 24),Z2522,Z2522⟩⟩,⟨⟨Z483,Z3708,Z483,Z483⟩,⟨Z1239,(R Z4855 u32 32),Z1239,Z1239⟩,⟨Z1973,(R Z5739 u32 32),Z1973,Z1973⟩,⟨(R u113 Z2713 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2891,Z7776,(R u65 Z71 65)⟩,⟨(R Z693 u16 16),Z4103,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1470 29),Z5069,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2223,Z6574,Z2223,Z2223⟩⟩,⟨⟨(R u65 Z233 65),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z972,Z4400,Z972,Z972⟩,⟨Z1730,Z5273,Z1730,Z1730⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6916 u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u103 Z342 103),Z3495,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1133,Z4746,Z1133,Z1133⟩,⟨Z1856,(R Z5532 u32 32),Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z518,Z3761,Z518,Z518⟩,⟨(R u29 Z1255 29),Z4909,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z5981 u24 24),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u126 Z2768 126),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u60 Z2961 60),(R Z7841 u64 64),(R u65 Z125 65)⟩,⟨Z750,Z4167,Z750,Z750⟩,⟨(R u93 Z1496 93),Z5117,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2247,(R Z6651 u64 64),Z2247,Z2247⟩⟩,⟨⟨Z266,Z3323,Z266,Z266⟩,⟨(R u28 Z1003 28),Z4494,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z1786 u39 39),Z5348,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2472,(R Z7021 u64 64),Z2472,Z2472⟩⟩,⟨⟨Z382,Z3581,Z382,Z382⟩,⟨(R Z1170 u24 24),Z4775,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z1880 45),(R Z5598 u32 32),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2604 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z545,Z3813,Z545,Z545⟩,⟨(R u28 Z1321 28),Z4942,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u103 Z2058 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2846,(R Z7654 u24 24),(R u65 Z26 65)⟩,⟨Z569,Z3875,Z569,Z569⟩,⟨Z1376,Z4987,Z1376,Z1376⟩,⟨(R u45 Z2090 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩⟩,⟨⟨Z167,(R u60 (R u28 Z3056 28) 60),Z167,Z167⟩,⟨Z907,Z4235,Z907,Z907⟩,⟨(R u93 Z1581 93),Z5179,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6799,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨Z294,Z3385,Z294,Z294⟩,⟨Z1042,(R Z4536 u32 32),Z1042,Z1042⟩,⟨Z1825,(R Z5420 u32 32),Z1825,Z1825⟩,⟨(R u113 Z2509 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z455,Z3654,Z455,Z455⟩,⟨Z1200,Z4828,Z1200,Z1200⟩,⟨Z1954,(R (R Z5710 u32 32) u106 106),Z1954,Z1954⟩,⟨Z2670,(R (R (R Z7426 u16 16) u24 24) u80 80),Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2879,Z7741,(R u1 Z43 1)⟩,⟨(R (R Z616 u80 80) u92 92),Z4051,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u28 Z1416 28),(R Z5038 u106 106),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2197,Z6535,Z2197,Z2197⟩⟩,⟨⟨Z191,(R u126 (R Z3205 u125 125) 126),Z191,Z191⟩,⟨Z941,(R Z4343 u106 106),Z941,Z941⟩,⟨(R (R Z1658 u80 80) u92 92),Z5241,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u109 Z2322 109),Z6849,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z326 u39 39),Z3455,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1114,(R Z4656 u106 106),Z1114,Z1114⟩,⟨Z1844,(R Z5488 u106 106),Z1844,Z1844⟩,⟨(R u49 Z2528 49),(R Z7232 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z496,Z3716,Z496,Z496⟩,⟨Z1243,Z4864,Z1243,Z1243⟩,⟨(R u103 Z2004 103),Z5779,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2734,(R (R Z7453 u16 16) u80 80),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2916,Z7797,(R u1 Z91 1)⟩,⟨Z714,Z4134,Z714,Z714⟩,⟨(R u29 Z1477 29),Z5088,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2230,Z6587,Z2230,Z2230⟩⟩,⟨⟨Z250,(R u127 (R u126 Z3294 126) 127),Z250,Z250⟩,⟨Z983,Z4408,Z983,Z983⟩,⟨Z1736,(R Z5292 u106 106),Z1736,Z1736⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z6936 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u103 Z346 103),Z3501,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1139,Z4754,Z1139,Z1139⟩,⟨Z1861,(R Z5537 u32 32),Z1861,Z1861⟩,⟨Z2575,(R (R Z7304 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z525,Z3765,Z525,Z525⟩,⟨(R u93 Z1286 93),(R Z4914 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z6006,Z2041,Z2041⟩,⟨Z2773,(R (R Z7471 u16 16) u80 80),Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z2996 u106 106) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4176,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1508 29),Z5134,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 Z2252 60),(R (R Z6716 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z275,Z3333,Z275,Z275⟩,⟨Z1016,(R Z4515 u32 32),Z1016,Z1016⟩,⟨(R Z1791 u39 39),(R Z5363 u32 32),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2482 u111 111),(R (R Z7069 u16 16) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z392,Z3594,Z392,Z392⟩,⟨Z1175,Z4780,Z1175,Z1175⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5603 u32 32),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2614 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z550,Z3823,Z550,Z550⟩,⟨Z1342,Z4948,Z1342,Z1342⟩,⟨(R u103 Z2062 103),(R (R Z6235 u16 16) u80 80),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2816 103),Z7494,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z2865 u24 24) u64 64),(R (R Z7666 u24 24) u64 64),(R u65 Z30 65)⟩,⟨(R u28 Z579 28),(R Z4005 u32 32),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1401,(R Z5002 u32 32),Z1401,Z1401⟩,⟨(R u109 Z2122 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z175,(R u60 Z3066 60),Z175,Z175⟩,⟨Z923,Z4258,Z923,Z923⟩,⟨(R u93 Z1591 93),Z5203,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2298 45),Z6812,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z298,Z3399,Z298,Z298⟩,⟨(R u29 Z1057 29),(R Z4540 u32 32),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1829,(R Z5443 u32 32),Z1829,Z1829⟩,⟨(R u113 Z2513 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z469,Z3674,Z469,Z469⟩,⟨Z1231,Z4840,Z1231,Z1231⟩,⟨Z1962,(R (R Z5718 u32 32) u106 106),Z1962,Z1962⟩,⟨Z2677,(R (R (R Z7430 u16 16) u24 24) u80 80),Z2677,Z2677⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2883,Z7748,(R u65 Z63 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4077 u32 32),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 (R u28 Z1423 28) 60),Z5057,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨Z2209,Z6543,Z2209,Z2209⟩⟩,⟨⟨(R u1 Z195 1),(R u126 (R Z3209 u125 125) 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z959,Z4354,Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5253,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2329,Z6857,Z2329,Z2329⟩⟩,⟨⟨Z331,Z3462,Z331,Z331⟩,⟨(R Z1119 u24 24),Z4695,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1848,Z5509,Z1848,Z1848⟩,⟨(R u49 Z2532 49),(R Z7264 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z506,Z3733,Z506,Z506⟩,⟨Z1247,(R Z4884 u106 106),Z1247,Z1247⟩,⟨(R u103 Z2010 103),Z5807,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2747,(R (R Z7459 u16 16) u80 80),Z2747,Z2747⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u113 Z2933 113),Z7801,(R u1 Z101 1)⟩,⟨(R Z720 u80 80),(R Z4145 u32 32),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1485 93),Z5096,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2237 u111 111),Z6601,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z257,(R u126 Z3304 126),Z257,Z257⟩,⟨Z988,(R Z4442 u106 106),Z988,Z988⟩,⟨Z1757,Z5322,Z1757,Z1757⟩,⟨Z2435,(R (R Z6941 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z357,Z3527,Z357,Z357⟩,⟨Z1144,Z4758,Z1144,Z1144⟩,⟨Z1865,Z5555,Z1865,Z1865⟩,⟨(R u49 Z2587 49),(R Z7341 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z533,Z3787,Z533,Z533⟩,⟨(R u93 Z1299 93),Z4924,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2045,(R (R Z6042 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u126 Z2777 126),(R (R Z7476 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨Z146,(R u60 Z3007 60),Z146,Z146⟩,⟨(R u49 (R u1 Z849 1) 49),Z4200,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5142 u32 32),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u60 Z2256 60),(R (R Z6779 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z282,Z3341,Z282,Z282⟩,⟨Z1022,(R Z4519 u32 32),Z1022,Z1022⟩,⟨Z1799,(R Z5368 u32 32),Z1799,Z1799⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7075 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R Z401 u80 80),Z3620,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1181,Z4793,Z1181,Z1181⟩,⟨Z1931,Z5621,Z1931,Z1931⟩,⟨Z2626,(R (R (R Z7411 u16 16) u24 24) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z556,Z3830,Z556,Z556⟩,⟨(R Z1354 u92 92),Z4962,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u103 Z2066 103),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u127 Z2822 127),(R (R Z7511 u24 24) u64 64),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u103 Z2830 103) 127),(R (R Z7577 u24 24) u64 64),(R u65 Z19 65)⟩,⟨Z561,Z3855,Z561,Z561⟩,⟨(R Z1359 u92 92),Z4973,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2072,(R (R Z6314 u16 16) u80 80),Z2072,Z2072⟩⟩,⟨⟨Z159,(R u127 Z3038 127),Z159,Z159⟩,⟨Z883,Z4215,Z883,Z883⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5158 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u60 Z2262 60),(R (R Z6785 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z287,Z3359,Z287,Z287⟩,⟨Z1034,(R (R Z4528 u32 32) u106 106),Z1034,Z1034⟩,⟨Z1818,Z5384,Z1818,Z1818⟩,⟨(R u49 Z2497 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3641,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1190,(R Z4802 u32 32),Z1190,Z1190⟩,⟨Z1945,(R (R Z5656 u32 32) u106 106),Z1945,Z1945⟩,⟨(R u60 Z2646 60),(R (R Z7417 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2871,(R (R Z7672 u24 24) u64 64),(R u1 Z36 1)⟩,⟨Z595,Z4015,Z595,Z595⟩,⟨(R Z1407 u92 92),(R Z5008 u32 32),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2157,Z6350,Z2157,Z2157⟩⟩,⟨⟨Z184,(R u45 (R u29 Z3124 29) 45),Z184,Z184⟩,⟨Z929,Z4298,Z929,Z929⟩,⟨Z1641,(R Z5215 u106 106),Z1641,Z1641⟩,⟨(R u45 Z2304 45),(R Z6823 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z305,Z3424,Z305,Z305⟩,⟨(R u93 Z1083 93),(R Z4595 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,(R (R Z5457 u32 32) u106 106),Z1834,Z1834⟩,⟨(R u113 Z2518 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z477,Z3690,Z477,Z477⟩,⟨Z1236,(R (R Z4852 u32 32) u106 106),Z1236,Z1236⟩,⟨Z1969,(R (R Z5733 u32 32) u106 106),Z1969,Z1969⟩,⟨(R u49 Z2682 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2888,Z7769,(R u65 Z68 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4095 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u28 Z1434 28) u32 32),Z5064,(R (R u28 Z1434 28) u32 32),(R (R u28 Z1434 28) u32 32)⟩,⟨Z2217,(R Z6565 u64 64),Z2217,Z2217⟩⟩,⟨⟨(R u65 Z226 65),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z969,(R Z4380 u32 32),Z969,Z969⟩,⟨Z1712,(R Z5263 u32 32),Z1712,Z1712⟩,⟨(R u45 Z2336 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u103 Z336 103),Z3489,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1127,Z4742,Z1127,Z1127⟩,⟨Z1853,(R Z5521 u32 32),Z1853,Z1853⟩,⟨(R u113 Z2553 113),Z7280,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z511 u106 106),Z3758,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1252,Z4904,Z1252,Z1252⟩,⟨(R u103 Z2022 103),(R (R Z5970 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2759 u62 62),(R (R Z7464 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u60 Z2949 60),(R Z7822 u64 64),(R u65 Z116 65)⟩,⟨(R Z746 u16 16),Z4156,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),Z5109,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2243,Z6639,Z2243,Z2243⟩⟩,⟨⟨Z263,Z3319,Z263,Z263⟩,⟨(R u28 Z997 28),(R Z4470 u32 32),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R Z1763 u106 106),Z5336,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6975 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3536,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1165,Z4772,Z1165,Z1165⟩,⟨Z1870,(R Z5587 u32 32),Z1870,Z1870⟩,⟨Z2600,(R Z7387 u64 64),Z2600,Z2600⟩⟩,⟨⟨Z542,Z3801,Z542,Z542⟩,⟨Z1315,Z4933,Z1315,Z1315⟩,⟨Z2050,Z6078,Z2050,Z2050⟩,⟨Z2787,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2840,(R Z7644 u24 24),(R u65 Z23 65)⟩,⟨Z565,Z3861,Z565,Z565⟩,⟨(R u28 Z1368 28),Z4981,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2083,(R (R Z6322 u16 16) u80 80),Z2083,Z2083⟩⟩,⟨⟨Z164,(R Z3049 u124 124),Z164,Z164⟩,⟨Z904,(R Z4227 u106 106),Z904,Z904⟩,⟨(R u29 Z1565 29),(R Z5172 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2286,(R (R Z6791 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨Z291,Z3378,Z291,Z291⟩,⟨(R Z1039 u92 92),(R Z4533 u32 32),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1822,Z5404,Z1822,Z1822⟩,⟨(R u113 Z2506 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3647,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1197,(R Z4815 u32 32),Z1197,Z1197⟩,⟨Z1949,Z5667,Z1949,Z1949⟩,⟨Z2664,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2875,Z7734,(R u1 Z40 1)⟩,⟨(R Z613 u80 80),Z4031,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1411 u92 92),Z5024,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2162,(R Z6465 u24 24),Z2162,Z2162⟩⟩,⟨⟨Z188,(R u126 Z3198 126),Z188,Z188⟩,⟨Z933,(R Z4328 u32 32),Z933,Z933⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5224 u32 32),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u109 Z2314 109),Z6842,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z317,Z3451,Z317,Z317⟩,⟨Z1101,(R Z4651 u106 106),Z1101,Z1101⟩,⟨Z1838,(R Z5466 u106 106),Z1838,Z1838⟩,⟨(R u49 Z2523 49),(R Z7229 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z486,Z3710,Z486,Z486⟩,⟨Z1240,Z4859,Z1240,Z1240⟩,⟨Z1974,(R Z5743 u32 32),Z1974,Z1974⟩,⟨(R u113 Z2714 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨Z88,Z2892,(R Z7781 u64 64),Z88⟩,⟨(R Z694 u16 16),Z4123,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1472 29),(R Z5077 u32 32),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2224,Z6575,Z2224,Z2224⟩⟩,⟨⟨Z244,(R u127 (R (R Z3263 u111 111) u125 125) 127),Z244,Z244⟩,⟨Z979,Z4401,Z979,Z979⟩,⟨Z1733,(R Z5278 u106 106),Z1733,Z1733⟩,⟨(R u109 Z2359 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z343,Z3496,Z343,Z343⟩,⟨Z1134,Z4747,Z1134,Z1134⟩,⟨Z1858,(R Z5533 u32 32),Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z519,Z3762,Z519,Z519⟩,⟨(R u29 Z1261 29),(R Z4910 u32 32),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z5983 u24 24),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u126 Z2769 126),(R (R Z7468 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u60 Z2962 60),(R Z7842 u64 64),(R u65 Z126 65)⟩,⟨(R Z771 u80 80),Z4170,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5121,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 Z2248 60),Z6658,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z267,Z3325,Z267,Z267⟩,⟨(R u28 Z1004 28),Z4495,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z1787 u39 39),(R Z5352 u32 32),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2473,Z7022,Z2473,Z2473⟩⟩,⟨⟨Z385,Z3582,Z385,Z385⟩,⟨(R Z1171 u24 24),(R Z4777 u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5599 u32 32),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2605 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z546,Z3816,Z546,Z546⟩,⟨(R u28 Z1322 28),Z4943,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u103 Z2059 103),(R Z6229 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2810 u39 39),(R (R Z7486 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2852,(R Z7657 u24 24),(R u65 Z27 65)⟩,⟨(R u28 Z573 28),Z3881,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1380,(R Z4991 u32 32),Z1380,Z1380⟩,⟨(R u45 Z2095 45),(R (R Z6331 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩⟩,⟨⟨Z172,(R u60 Z3060 60),Z172,Z172⟩,⟨Z908,Z4239,Z908,Z908⟩,⟨(R u93 Z1582 93),Z5193,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2293 u124 124),Z6800,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z295,Z3392,Z295,Z295⟩,⟨(R u29 Z1044 29),(R Z4537 u32 32),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,Z5426,Z1826,Z1826⟩,⟨(R u113 Z2510 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z459,Z3656,Z459,Z459⟩,⟨Z1228,(R Z4831 u106 106),Z1228,Z1228⟩,⟨Z1956,(R Z5711 u32 32),Z1956,Z1956⟩,⟨Z2673,(R (R (R Z7427 u16 16) u24 24) u80 80),Z2673,Z2673⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2880,Z7742,(R u1 Z44 1)⟩,⟨(R (R Z617 u80 80) u92 92),Z4058,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u60 (R u28 Z1417 28) 60),Z5042,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨Z2198,Z6538,Z2198,Z2198⟩⟩,⟨⟨Z192,(R u126 (R Z3206 u125 125) 126),Z192,Z192⟩,⟨Z953,Z4350,Z953,Z953⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5242,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2324 109),Z6850,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z328,Z3456,Z328,Z328⟩,⟨(R Z1116 u24 24),(R Z4659 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1845,(R Z5489 u106 106),Z1845,Z1845⟩,⟨(R u49 Z2529 49),Z7248,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z497,Z3718,Z497,Z497⟩,⟨Z1244,(R Z4869 u106 106),Z1244,Z1244⟩,⟨(R u103 Z2006 103),(R Z5797 u106 106),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2737,(R (R Z7454 u16 16) u80 80),Z2737,Z2737⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u113 Z2921 113),Z7798,(R u1 Z92 1)⟩,⟨Z715,Z4138,Z715,Z715⟩,⟨(R u29 Z1481 29),Z5090,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2231,Z6591,Z2231,Z2231⟩⟩,⟨⟨Z251,(R u127 Z3298 127),Z251,Z251⟩,⟨Z984,(R Z4425 u32 32),Z984,Z984⟩,⟨Z1750,(R Z5293 u106 106),Z1750,Z1750⟩,⟨(R u45 Z2383 45),(R (R Z6938 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z347,Z3503,Z347,Z347⟩,⟨Z1140,Z4755,Z1140,Z1140⟩,⟨Z1862,(R Z5538 u32 32),Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z528,Z3767,Z528,Z528⟩,⟨(R u93 Z1287 93),Z4915,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2042,Z6018,Z2042,Z2042⟩,⟨(R u126 Z2774 126),(R (R Z7472 u16 16) u80 80),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2999,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z776 u111 111),Z4190,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u93 Z1527 93),(R Z5138 u32 32),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2253,(R (R Z6733 u16 16) u80 80),Z2253,Z2253⟩⟩,⟨⟨Z276,Z3335,Z276,Z276⟩,⟨Z1018,(R Z4516 u32 32),Z1018,Z1018⟩,⟨(R u103 Z1796 103),(R Z5364 u32 32),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R (R Z7070 u16 16) u24 24) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z395,Z3595,Z395,Z395⟩,⟨Z1177,Z4786,Z1177,Z1177⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5604 u32 32),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2615 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z551,Z3825,Z551,Z551⟩,⟨Z1343,Z4953,Z1343,Z1343⟩,⟨(R u103 Z2063 103),(R (R Z6294 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u127 Z2818 127),Z7495,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2866 u24 24) u64 64),(R Z7667 u24 24),(R u65 Z31 65)⟩,⟨Z580,(R Z4006 u32 32),Z580,Z580⟩,⟨Z1402,(R Z5003 u32 32),Z1402,Z1402⟩,⟨(R Z2133 u106 106),(R (R Z6342 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩⟩,⟨⟨Z176,(R u60 (R u28 Z3067 28) 60),Z176,Z176⟩,⟨Z924,Z4260,Z924,Z924⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5204,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2299 45),(R Z6819 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z299,Z3401,Z299,Z299⟩,⟨(R u93 Z1070 93),Z4555,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z5449,Z1830,Z1830⟩,⟨(R u113 Z2514 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z471,Z3675,Z471,Z471⟩,⟨Z1232,Z4844,Z1232,Z1232⟩,⟨Z1963,(R Z5719 u32 32),Z1963,Z1963⟩,⟨(R Z2678 u124 124),(R (R (R Z7431 u16 16) u24 24) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2884,Z7751,(R u65 Z64 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R Z4078 u32 32),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u28 Z1427 28),Z5058,(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨Z2210,Z6546,Z2210,Z2210⟩⟩,⟨⟨(R u1 Z200 1),(R u127 Z3242 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z960,Z4376,Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5258 u32 32),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2330 45),(R Z6862 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z332,Z3463,Z332,Z332⟩,⟨(R Z1121 u24 24),Z4733,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1849,(R Z5510 u32 32),Z1849,Z1849⟩,⟨(R u113 Z2549 113),Z7266,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3735,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1248,(R Z4885 u106 106),Z1248,Z1248⟩,⟨(R u103 Z2013 103),(R Z5838 u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2750,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u113 Z2934 113),(R Z7802 u64 64),(R u1 Z102 1)⟩,⟨(R Z721 u80 80),(R Z4146 u32 32),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1486 93),Z5097,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2238 u111 111),Z6603,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z258,(R u126 Z3305 126),Z258,Z258⟩,⟨Z989,Z4450,Z989,Z989⟩,⟨(R Z1759 u106 106),Z5327,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2446,(R (R Z6942 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z360,Z3528,Z360,Z360⟩,⟨Z1145,(R Z4761 u106 106),Z1145,Z1145⟩,⟨Z1866,(R Z5566 u106 106),Z1866,Z1866⟩,⟨(R u49 Z2588 49),(R Z7369 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z534,Z3793,Z534,Z534⟩,⟨Z1304,(R Z4926 u32 32),Z1304,Z1304⟩,⟨Z2046,(R (R Z6043 u16 16) u80 80),Z2046,Z2046⟩,⟨(R u126 Z2778 126),(R (R Z7477 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨Z147,(R u60 Z3008 60),Z147,Z147⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4209 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5143 u32 32),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 Z2258 60),(R (R Z6780 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z283,Z3351,Z283,Z283⟩,⟨Z1025,(R Z4520 u32 32),Z1025,Z1025⟩,⟨Z1800,(R Z5369 u32 32),Z1800,Z1800⟩,⟨(R u49 Z2490 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z402,Z3632,Z402,Z402⟩,⟨Z1182,Z4795,Z1182,Z1182⟩,⟨Z1936,(R Z5632 u106 106),Z1936,Z1936⟩,⟨Z2628,(R (R Z7413 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z557,Z3835,Z557,Z557⟩,⟨(R Z1355 u92 92),Z4966,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2067,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2067,Z2067⟩,⟨(R u103 Z2823 103),Z7546,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37193 ok37193)
