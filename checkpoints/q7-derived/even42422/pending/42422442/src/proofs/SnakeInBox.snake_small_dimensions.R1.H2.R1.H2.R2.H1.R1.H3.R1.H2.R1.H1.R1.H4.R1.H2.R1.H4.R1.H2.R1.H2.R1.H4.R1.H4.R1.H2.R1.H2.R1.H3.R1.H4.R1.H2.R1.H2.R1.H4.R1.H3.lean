import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s29589 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086752798) (lf 7674737355146901635140) (lf 57349)) (node (lf 131403384938639) (lf 7822203208151649861676) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106587207) (lf 9298239993616737894484) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724904574675183108148) (lf 7305577260705321746440) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2885804043) (lf 918833285130903604) (lf 2885804043) (lf 2885804043)) (node (lf 1007679) (lf 9297969756748374245422) (lf 1007679) (lf 1007679)) (node (lf 761933) (lf 1130517865075179532) (lf 761933) (lf 761933)) (node (lf 1148555360443547838) (lf 9002983960264349253640) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1515671) (lf 963882483530252364) (lf 1515671) (lf 1515671)) (node (lf 125908377247941) (lf 918833286473154612) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 828752501791981604) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 1107967979624464406) (lf 3391789) (lf 3391789))) (node (node (lf 3825524745) (lf 954857684640038942) (lf 3825524745) (lf 3825524745)) (node (lf 8117504253868195217548) (lf 1135019264605519944) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 936856485035114564) (lf 1957999) (lf 1957999)) (node (lf 3539287) (lf 7674674288259443916838) (lf 3539287) (lf 3539287)))) (node (node (node (lf 7158066364012550996100) (lf 138551552344094) (lf 9076861048134287851600) (lf 7158066364012550996100)) (node (lf 11216124835161333678124) (lf 94563235004460) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9076798002144061571270) (lf 1130480481410842632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298262528114529304756) (lf 8707601867903835865096) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 43433863536651) (lf 13086818368) (lf 43433863536651) (lf 43433863536651)) (node (lf 2056363) (lf 1080959575597318190) (lf 2056363) (lf 2056363)) (node (lf 53332690018385) (lf 85221681004558) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162371) (lf 9002839847275296391180) (lf 3162371) (lf 3162371))) (node (node (lf 1269899) (lf 138549404860494) (lf 1269899) (lf 1269899)) (node (lf 126458200121538) (lf 9371909858729212428340) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577781959) (lf 1130512369261789222) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 936838887815643172) (lf 3359035) (lf 3359035))) (node (node (lf 3020251147) (lf 954862082686615582) (lf 3020251147) (lf 3020251147)) (node (lf 1712209) (lf 131948912312392) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374758) (lf 1130522267014070342) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3195235) (lf 891813885987192880) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13221601413) (lf 107213927071788) (lf 13221601413) (lf 13221601413)) (node (lf 93091568025196665124454420) (lf 7896125292435443646508) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777879) (lf 891797947497889800) (lf 1777879) (lf 1777879)) (node (lf 16577798329) (lf 1044909887320358920) (lf 16577798329) (lf 16577798329))) (node (node (lf 1712269) (lf 10939531328) (lf 1712269) (lf 1712269)) (node (lf 16980091053) (lf 954858784957300782) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 747682760227078164) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 9076536752677232869390) (lf 3211529) (lf 3211529))) (node (node (lf 417827) (lf 117660831187030) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 954875276826345536) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 107762541953072) (lf 15906726059) (lf 15906726059)) (node (lf 3260741) (lf 7674728330355460833316) (lf 3260741) (lf 3260741))) (node (node (lf 59926672416781) (lf 5235081246) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 963882476886474828) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 1071971070926241872) (lf 7584194665) (lf 7584194665)) (node (lf 3195253) (lf 1044943972181000240) (lf 3195253) (lf 3195253)))) (node (node (node (lf 10134560903) (lf 107214061289518) (lf 10134560903) (lf 10134560903)) (node (lf 7986421799) (lf 8855401020266358947884) (lf 7986421799) (lf 7986421799)) (node (lf 1826971) (lf 698136016963354636) (lf 1826971) (lf 1826971)) (node (lf 2056435) (lf 8707745983091911983112) (lf 2056435) (lf 2056435))) (node (node (lf 14295408787) (lf 5235081283) (lf 14295408787) (lf 14295408787)) (node (lf 565315) (lf 98961281515572) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 85222217875478) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 7674728321559367811092) (lf 3440925) (lf 3440925))) (node (node (lf 1026919682161262724) (lf 139646433230915) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928820162629) (lf 1144030862041055296) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 135250333057072) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408207) (lf 8707836070477622345764) (lf 3408207) (lf 3408207))) (node (node (lf 1433647) (lf 1135023662652096542) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 1080981565829988430) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124990160) (lf 1130534363923857512) (lf 132507124990160) (lf 132507124990160)) (node (lf 3383707) (lf 7969876246530466807864) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 112163272884254) (lf 8560226106682844512324) (lf 1106053)) (node (lf 1071961176664260750) (lf 9297942734051098345516) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254295) (lf 1135024762163822678) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662517) (lf 6789077433839769534472) (lf 16443662517) (lf 16443662517))) (node (node (lf 5167489035) (lf 98962489376803) (lf 5167489035) (lf 5167489035)) (node (lf 1548467) (lf 95662746632238) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 1062934733606715404) (lf 16980353229) (lf 16980353229)) (node (lf 8523849825) (lf 6051171644292049518604) (lf 8523849825) (lf 8523849825))) (node (node (lf 1220745) (lf 1080976073842098252) (lf 1220745) (lf 1220745)) (node (lf 1026932878448541828) (lf 954862082686828596) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 972867689868099620) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 9076861016248450646038) (lf 3457327) (lf 3457327))) (node (node (lf 3288637449) (lf 1135001672419213342) (lf 3288637449) (lf 3288637449)) (node (lf 8707854109071898083468) (lf 131948912164936) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030076637231) (lf 1044942876092203076) (lf 61030076637231) (lf 61030076637231)) (node (lf 3391835) (lf 7674728331454972461094) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 878297596391964716) (lf 9076861061328427384936) (lf 2483101701)) (node (lf 12148170899) (lf 1080958476085624876) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 1130484879457419272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13798732086116386390102) (lf 7231871349203642138632) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 9961593105863866925062) (lf 5235015715) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362575925) (lf 7822338317239982850094) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 1130511268139532302) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227907) (lf 9076861010750892507148) (lf 3227907) (lf 3227907))) (node (node (lf 156136825651220) (lf 963886874261880899) (lf 156136825651220) (lf 156136825651220)) (node (lf 1035945575395639430) (lf 9298239976024551850036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 1044926383417786406) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 1071946878650023972) (lf 3506491) (lf 3506491))) (node (node (lf 11745468587) (lf 1135006070465789982) (lf 11745468587) (lf 11745468587)) (node (lf 53331750412361) (lf 1144046255204073544) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983726) (lf 1130533262130511942) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3228009) (lf 1062950674377408560) (lf 3228009) (lf 3228009)))) (node (node (node (lf 7231862348606289805445) (lf 94564442988588) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973625493) (lf 954857684640317484) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007709) (lf 972862740790706184) (lf 1007709) (lf 1007709)) (node (lf 16443449529) (lf 1107960283043069960) (lf 16443449529) (lf 16443449529))) (node (node (lf 1543675923) (lf 131948912074816) (lf 1543675923) (lf 1543675923)) (node (lf 4362592287) (lf 963865984212058158) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 1130512368053829652) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 972855590743572494) (lf 3195149) (lf 3195149))) (node (node (lf 1466531) (lf 1135024762163740739) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 1135019264605519936) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 114359611818032) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211591) (lf 9002893903664964468772) (lf 3211591) (lf 3211591))) (node (node (lf 90673421184014633310388236) (lf 112155421147166) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430150867) (lf 1080976068271931468) (lf 14430150867) (lf 14430150867)) (node (lf 7584194609) (lf 1107999867945271376) (lf 7584194609) (lf 7584194609)) (node (lf 3252619) (lf 1107994367903711280) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 95668451147822) (lf 11208351879) (lf 11208351879)) (node (lf 11437260579666500304918) (lf 1135001672419639340) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 2056395) (lf 738675560435449868) (lf 2056395) (lf 2056395)) (node (lf 114852565098911132447113276) (lf 7674737322161552801800) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 954862087049461892) (lf 116561319460936) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1614019) (lf 1080962874132135988) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1130512368188047382) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 738672805482364950) (lf 3359007) (lf 3359007))) (node (node (lf 127005338427527) (lf 1135039060579942512) (lf 127005338427527) (lf 127005338427527)) (node (lf 100344827939109294114947140) (lf 1144031961552699456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091597) (lf 891813891691561016) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211601) (lf 9076843009546522525732) (lf 3211601) (lf 3211601))) (node (node (lf 26941189316623) (lf 1135024762163740702) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726246480931749908) (lf 138546787385422) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913395) (lf 1130538761970434152) (lf 7986913395) (lf 7986913395)) (node (lf 3506559) (lf 7674737348549831868472) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597573) (lf 6442999838) (lf 9002983993249698086980) (lf 1597573)) (node (lf 62125695688749) (lf 7822230229749414133804) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 9372081014206750490710) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549845) (lf 6125057697579801018376) (lf 16980549845) (lf 16980549845))) (node (node (lf 11610988683) (lf 1080962874132160564) (lf 11610988683) (lf 11610988683)) (node (lf 1564851) (lf 1080959575597252654) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 1098963530625744908) (lf 6510338079) (lf 6510338079)) (node (lf 8523620417) (lf 6789140486433576091660) (lf 8523620417) (lf 8523620417))) (node (node (lf 14563844233) (lf 116553870327875) (lf 14563844233) (lf 14563844233)) (node (lf 47834058006599) (lf 1135006070466002996) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 1107975678689460260) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 7674593222366639472676) (lf 3391797) (lf 3391797))) (node (node (lf 7046733833) (lf 954858784151683102) (lf 7046733833) (lf 7046733833)) (node (lf 61028331806735) (lf 116554675683400) (lf 61028331806735) (lf 61028331806735)) (node (lf 110620845065368920025317422) (lf 1071964473856475204) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3539291) (lf 7969930279830390702118) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630618117) (lf 94562496806956) (lf 4630618117) (lf 4630618117)) (node (lf 64324987412517) (lf 94563235069996) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106603593) (lf 747682759421771784) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783959) (lf 8560036922513145774088) (lf 17114783959) (lf 17114783959))) (node (node (lf 9597722761) (lf 116559171977280) (lf 9597722761) (lf 9597722761)) (node (lf 4094074925) (lf 9298077843139431333934) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 1130517865209397262) (lf 827427) (lf 827427)) (node (lf 3318163) (lf 738668407435853838) (lf 3318163) (lf 3318163))) (node (node (lf 1288063580368977934) (lf 1080980466318344259) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 40136939708425) (lf 5235081280) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145189) (lf 1071947981182058534) (lf 16175145189) (lf 16175145189)) (node (lf 3408193) (lf 7305739405685070168100) (lf 3408193) (lf 3408193))) (node (node (lf 1417261) (lf 5235015710) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 1080976068271784012) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 1130538759688732742) (lf 62129856946257) (lf 62129856946257)) (node (lf 3244397) (lf 891820483057057840) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2617319431) (lf 1144008874291871788) (lf 2617319431) (lf 2617319431)) (node (lf 9002857885867424759972) (lf 1135001672419491884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827037) (lf 1062934733338279944) (lf 1827037) (lf 1827037)) (node (lf 135256306548920) (lf 7969822176946659196936) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 7748434236364146507923) (lf 138551552344128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1040447) (lf 1080959575597514798) (lf 1040447) (lf 1040447)) (node (lf 1925283) (lf 1044920335634071572) (lf 1925283) (lf 1925283)) (node (lf 3244303) (lf 6789140490831622602772) (lf 3244303) (lf 3244303))) (node (node (lf 3557072901) (lf 131952334995552) (lf 3557072901) (lf 3557072901)) (node (lf 57730333745161) (lf 6443089984) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016824881924623630630956) (lf 127553751547952) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3342663) (lf 8707755005684329529380) (lf 3342663) (lf 3342663))) (node (node (lf 130303739125925) (lf 1080976068271767582) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309182611) (lf 9372026965513663807564) (lf 16309182611) (lf 16309182611)) (node (lf 7583965233) (lf 1062968269717995608) (lf 7583965233) (lf 7583965233)) (node (lf 3219847) (lf 1044953867785797680) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 1135002774548742190) (lf 13356032135) (lf 13356032135)) (node (lf 1515577) (lf 9372080991117006307372) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 137998104920076) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054572732) (lf 8781541966586139164680) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5838725143) (lf 13087014984) (lf 5838725143) (lf 5838725143)) (node (lf 1613893) (lf 98961281581108) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1044920335768289302) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 7674584207470803320854) (lf 3490079) (lf 3490079))) (node (node (lf 1035923583015338118) (lf 1144052852273938467) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939107644646129676) (lf 1135039055815114816) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590573) (lf 1044936279022436408) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375445) (lf 891803990382477350) (lf 3375445) (lf 3375445))) (node (node (lf 61026049810471) (lf 139646433230878) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311307415701) (lf 1144052852273938510) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880275) (lf 1099009161364930670) (lf 16577880275) (lf 16577880275)) (node (lf 94568939094046) (lf 9002902921859335503928) (lf 94568939094046) (lf 94568939094046))))) (node (node (node (node (lf 1335435) (lf 131954482479134) (lf 8560262136579375169606) (lf 1335435)) (node (lf 4362477613) (lf 9297969755648862617644) (lf 4362477613) (lf 4362477613)) (node (lf 119311441748167) (lf 9372081028500401651824) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443416757) (lf 7305649318299359805448) (lf 16443416757) (lf 16443416757))) (node (node (lf 13758734477) (lf 1144013269854871604) (lf 13758734477) (lf 13758734477)) (node (lf 1466539) (lf 95662746697774) (lf 1466539) (lf 1466539)) (node (lf 8523604047) (lf 738675560569667598) (lf 8523604047) (lf 8523604047)) (node (lf 7584096321) (lf 747674507178983436) (lf 7584096321) (lf 7584096321))) (node (node (lf 1777849) (lf 6443089987) (lf 1777849) (lf 1777849)) (node (lf 98530627489893313900199942) (lf 9371900851529957670964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257831) (lf 828753601303609382) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 9076545771971115532324) (lf 3359031) (lf 3359031))) (node (node (lf 7046897673) (lf 1135002771930857502) (lf 7046897673) (lf 7046897673)) (node (lf 100948774286038799349235726) (lf 117654187327560) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058031) (lf 936857584546742342) (lf 132507192058031) (lf 132507192058031)) (node (lf 3473761) (lf 8781623047872106397734) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074084997) (lf 918828887084204067) (lf 11074084997) (lf 11074084997)) (node (lf 64324987297813) (lf 1135001672419442732) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549291054346977352) (lf 828747552714588168) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1144050111280365782) (lf 882780298319101960) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 14026924169) (lf 117658683621440) (lf 14026924169) (lf 14026924169)) (node (lf 8389107757) (lf 95663954706478) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 1130533258372415502) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 7674584203072756809742) (lf 3482023) (lf 3482023))) (node (node (lf 10551960982613777367054) (lf 1144030862041055299) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57730333745223) (lf 131948912115776) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742795) (lf 1107976778201088038) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 8707691955289546227748) (lf 3547567) (lf 3547567))) (node (node (lf 24741897609229) (lf 131948912050206) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078771784) (lf 954875277631717452) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856913457) (lf 1044949473161969744) (lf 62129856913457) (lf 62129856913457)) (node (lf 3244399) (lf 1062957271447273520) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4764852231) (lf 95662008434734) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424645268) (lf 8855392013067104190508) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810587) (lf 1098963530357309448) (lf 1810587) (lf 1810587)) (node (lf 1024123) (lf 7305793433487435923464) (lf 1024123) (lf 1024123))) (node (node (lf 3556941829) (lf 112155286896675) (lf 3556941829) (lf 3556941829)) (node (lf 17114325167) (lf 9372026949020989390894) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 1071941933398343700) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 8707601874500905631764) (lf 3162391) (lf 3162391))) (node (node (lf 125906229502117) (lf 138549404860512) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772262603) (lf 963886874261880896) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 130852286480432) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375437) (lf 8781587017975575740452) (lf 3375437) (lf 3375437))) (node (node (lf 1062944631225090188) (lf 131948912164894) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 46734814781461) (lf 1080980466318344270) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057856721) (lf 1130538760896692312) (lf 132507057856721) (lf 132507057856721)) (node (lf 3441021) (lf 1099005860212703280) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1122439) (lf 98966985769012) (lf 1122439) (lf 1122439)) (node (lf 4362543157) (lf 7822230230848925761582) (lf 4362543157) (lf 4362543157)) (node (lf 6241820749) (lf 1130511268005314572) (lf 6241820749) (lf 6241820749)) (node (lf 8523800687) (lf 8560226073697495678984) (lf 8523800687) (lf 8523800687))) (node (node (lf 117657878806662) (lf 139651063988296) (lf 117657878806662) (lf 117657878806662)) (node (lf 97926090784102505085681668) (lf 1144013269854912564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 747687708499165220) (lf 15906676901) (lf 15906676901)) (node (lf 3326245) (lf 828744798566744086) (lf 3326245) (lf 3326245))) (node (node (lf 7046750245) (lf 783720896249823262) (lf 7046750245) (lf 7046750245)) (node (lf 130306155323589) (lf 954875276826345544) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855504637150434525356) (lf 1107986673805738040) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3539285) (lf 1062940778772693030) (lf 3539285) (lf 3539285))) (node (node (lf 91277957943850287122169894) (lf 6641611587432091074604) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9002984002601856041108) (lf 9371909876321398472788) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 64329148440629) (lf 630578717843881992) (lf 64329148440629) (lf 64329148440629)) (node (lf 98960543219742) (lf 8707836081472738623544) (lf 98960543219742) (lf 98960543219742)))))) (node (node (node (node (node (lf 90119) (lf 10939334686) (lf 7969885260326791331908) (lf 90119)) (node (lf 855780147877691534) (lf 7895990184446622285868) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426915254355) (lf 9372026969911710318676) (lf 65426915254355) (lf 65426915254355)) (node (lf 13724936101521842143284) (lf 7674512142180183867400) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 7453250302387237781643) (lf 98961281540148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 417835) (lf 9371756733043346669614) (lf 417835) (lf 417835)) (node (lf 1024093) (lf 972862741059141644) (lf 1024093) (lf 1024093)) (node (lf 1148555359906676926) (lf 9076770936559321677832) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1777815) (lf 112161125564492) (lf 1777815) (lf 1777815)) (node (lf 117111747289221) (lf 8855355988668131672116) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 882795697320525860) (lf 7449944167) (lf 7449944167)) (node (lf 3457325) (lf 7231952421693516349462) (lf 3457325) (lf 3457325))) (node (node (lf 7046897703) (lf 963864884028997662) (lf 7046897703) (lf 7046897703)) (node (lf 8707800064226900869260) (lf 1144026463994478664) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574799) (lf 1130517868833275972) (lf 69826572574799) (lf 69826572574799)) (node (lf 3211609) (lf 7969822193439333613606) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1089541) (lf 139648916504606) (lf 8707908156658962727000) (lf 1089541)) (node (lf 1466419) (lf 954857684640202796) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 698136016694919176) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 9002749773083725561864) (lf 2023543) (lf 2023543))) (node (node (lf 43432789794823) (lf 112161125400640) (lf 43432789794823) (lf 43432789794823)) (node (lf 2056347) (lf 1135002771931070510) (lf 2056347) (lf 2056347)) (node (lf 6510338129) (lf 137998239137806) (lf 6510338129) (lf 6510338129)) (node (lf 3187075) (lf 7305793435686459179020) (lf 3187075) (lf 3187075))) (node (node (lf 4093812749) (lf 138546787237955) (lf 4093812749) (lf 4093812749)) (node (lf 117661100425350) (lf 1080962874132398132) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577781927) (lf 936839992360697894) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 972867685371478052) (lf 3391803) (lf 3391803))) (node (node (lf 3154468875) (lf 963869282075574302) (lf 3154468875) (lf 3154468875)) (node (lf 44535523156041) (lf 138546787385416) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317913796782) (lf 1044943975603830854) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3309923) (lf 936849882931986480) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074183301) (lf 954870334929666092) (lf 11074183301) (lf 11074183301)) (node (lf 101716973740197) (lf 918828888426643500) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777877) (lf 1130512367248523272) (lf 1777877) (lf 1777877)) (node (lf 16577667257) (lf 1062924286098276360) (lf 16577667257) (lf 16577667257))) (node (node (lf 1712265) (lf 6442999872) (lf 1712265) (lf 1712265)) (node (lf 1564735) (lf 8855392014166615818286) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1130494775867523092) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 747675606690611214) (lf 3227913) (lf 3227913))) (node (node (lf 1351843) (lf 1080981569252753494) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 963882476215304256) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 138001863180336) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 7969876235535350530084) (lf 3293509) (lf 3293509))) (node (node (lf 59926403915789) (lf 6443040798) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 8855401037858544992332) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695761) (lf 1130534362313244752) (lf 62129722695761) (lf 62129722695761)) (node (lf 3277173) (lf 1062958370958917680) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11208302727) (lf 954858784151855150) (lf 11208302727) (lf 11208302727)) (node (lf 7986421783) (lf 9298122878036193493036) (lf 7986421783) (lf 7986421783)) (node (lf 1728715) (lf 1130481581190922252) (lf 1728715) (lf 1728715)) (node (lf 2056427) (lf 8781532959386884407304) (lf 2056427) (lf 2056427))) (node (node (lf 12147925125) (lf 13086867528) (lf 12147925125) (lf 12147925125)) (node (lf 581699) (lf 954862082686713908) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 137998776008726) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 7674737328758622568468) (lf 3473693) (lf 3473693))) (node (node (lf 1368103) (lf 139651063988320) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 117654187327552) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 138005219033136) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457359) (lf 8781623046772594769956) (lf 3457359) (lf 3457359))) (node (node (lf 26941189349415) (lf 1144030862041055262) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726248130400632900) (lf 1135024762163740750) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507124957392) (lf 1099005862830047336) (lf 132507124957392) (lf 132507124957392)) (node (lf 3408255) (lf 8560172056890246201400) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138821) (lf 13086867486) (lf 8560262135479863541828) (lf 1138821)) (node (lf 1071961176664227982) (lf 9371729710346070769708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003847) (lf 1144031961552781398) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576213) (lf 7231799291609604079624) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3020005381) (lf 98966986031156) (lf 3020005381) (lf 3020005381)) (node (lf 1548459) (lf 954858784151830574) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 1130533258238197772) (lf 6510338135) (lf 6510338135)) (node (lf 8523849793) (lf 6051207673089068548108) (lf 8523849793) (lf 8523849793))) (node (node (lf 1515669) (lf 1144026466477916236) (lf 1515669) (lf 1515669)) (node (lf 1026937276495052932) (lf 963869282075787316) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986864231) (lf 1044925283906158628) (lf 7986864231) (lf 7986864231)) (node (lf 3506479) (lf 747687701318516772) (lf 3506479) (lf 3506479))) (node (node (lf 7046832165) (lf 1144008871808172062) (lf 7046832165) (lf 7046832165)) (node (lf 44535523139655) (lf 138546787237960) (lf 44535523139655) (lf 44535523139655)) (node (lf 61029808201775) (lf 1130531062973005892) (lf 61029808201775) (lf 61029808201775)) (node (lf 3440987) (lf 7969876236634862157862) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630585349) (lf 810742501865848876) (lf 9076870070726705397868) (lf 4630585349)) (node (lf 16308936883) (lf 1135001672419377196) (lf 16308936883) (lf 16308936883)) (node (lf 9076798001593970114710) (lf 698140414741495816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783987) (lf 7305658325498614562824) (lf 17114783987) (lf 17114783987))) (node (node (lf 11745222795) (lf 10939383872) (lf 11745222795) (lf 11745222795)) (node (lf 4362575917) (lf 7896125293534955274286) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 891797947900542990) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 6051198666989325418510) (lf 3260675) (lf 3260675))) (node (node (lf 156136825651212) (lf 963886881576763476) (lf 156136825651212) (lf 156136825651212)) (node (lf 44535120453701) (lf 9372026952319524274228) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161865) (lf 1130531060959739942) (lf 7584161865) (lf 7584161865)) (node (lf 3522875) (lf 1098968476816900132) (lf 3522875) (lf 3522875))) (node (node (lf 15772000427) (lf 1144013269854748702) (lf 15772000427) (lf 15772000427)) (node (lf 62127843434569) (lf 1144052852273938504) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 1130534361642156102) (lf 1974385) (lf 1974385)) (node (lf 3309929) (lf 1071957873766367280) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1105927) (lf 1080958479508570156) (lf 1105927) (lf 1105927)) (node (lf 134702591025317) (lf 963864884029276204) (lf 134702591025317) (lf 134702591025317)) (node (lf 680011) (lf 1130522262853320712) (lf 680011) (lf 680011)) (node (lf 15638143161) (lf 7231952413996934955016) (lf 15638143161) (lf 15638143161))) (node (node (lf 5570207763) (lf 131954482479168) (lf 5570207763) (lf 5570207763)) (node (lf 8523358271) (lf 8855401021365870575662) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 936833944576983060) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 8781623034677966864398) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 1135024766928781398) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 1144026463994478656) (lf 57730333810761) (lf 57730333810761)) (node (lf 68727060930605) (lf 138002668585008) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227975) (lf 7674737337554715590692) (lf 3227975) (lf 3227975))) (node (node (lf 90673421238059478307651596) (lf 954875276826345502) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309199059) (lf 1135019264605683788) (lf 16309199059) (lf 16309199059)) (node (lf 62129722499121) (lf 1130538760359821392) (lf 62129722499121) (lf 62129722499121)) (node (lf 3309943) (lf 972891874627551280) (lf 3309943) (lf 3309943)))) (node (node (node (lf 13355835527) (lf 95663954616366) (lf 13355835527) (lf 13355835527)) (node (lf 11437512784544570687526) (lf 1144008871808598060) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1663131) (lf 747682759690207244) (lf 1663131) (lf 1663131)) (node (lf 139104664527069) (lf 7969885227341442498568) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237015) (lf 117653516124195) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 1135006070465888308) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 936833944711200790) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 6789140491931134230550) (lf 3408159) (lf 3408159))) (node (node (lf 95668720124038) (lf 1144046257687216240) (lf 95668720124038) (lf 95668720124038)) (node (lf 100344237589254090412032012) (lf 131948912312384) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 1130512370469748792) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244369) (lf 9076861023945032040484) (lf 3244369) (lf 3244369))) (node (node (lf 61026184060967) (lf 1144031961552699422) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311307530437) (lf 139646433230926) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852679251) (lf 1071986464089030764) (lf 7852679251) (lf 7852679251)) (node (lf 3539327) (lf 7969885253729721565240) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335431) (lf 13087014942) (lf 9076861041537218084932) (lf 1335431)) (node (lf 4362477615) (lf 7896017206044386557996) (lf 4362477615) (lf 4362477615)) (node (lf 103366625961301253300994070) (lf 1135039055815114848) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549813) (lf 738665108900970504) (lf 16980549813) (lf 16980549813))) (node (node (lf 13758472331) (lf 1135006073083625524) (lf 13758472331) (lf 13758472331)) (node (lf 1564843) (lf 1135002771931004974) (lf 1564843) (lf 1564843)) (node (lf 6376054863) (lf 1130537656284774412) (lf 6376054863) (lf 6376054863)) (node (lf 8389533793) (lf 7305649320498383061004) (lf 8389533793) (lf 8389533793))) (node (node (lf 14564139157) (lf 116561319460942) (lf 14564139157) (lf 14564139157)) (node (lf 43435608825863) (lf 1144013269854961716) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040927463) (lf 91269867372582) (lf 16040927463) (lf 16040927463)) (node (lf 3424565) (lf 7969741127546529169444) (lf 3424565) (lf 3424565))) (node (node (lf 3825606665) (lf 963865983540641822) (lf 3825606665) (lf 3825606665)) (node (lf 43435743043599) (lf 1080980466318344264) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735787) (lf 1130534361507938372) (lf 140203907735787) (lf 140203907735787)) (node (lf 3318163) (lf 8560226090190170095654) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 107213926957100) (lf 4630683653) (lf 4630683653)) (node (lf 31339638464533) (lf 963864884029227052) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348809) (lf 1130494775062216712) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 8707610875103090622472) (lf 16577781975) (lf 16577781975))) (node (node (lf 1171597) (lf 116553870237760) (lf 1171597) (lf 1171597)) (node (lf 499765) (lf 9371864819434403758126) (lf 499765) (lf 499765)) (node (lf 942183) (lf 1044920335231418382) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 6789140487533087719438) (lf 3326211) (lf 3326211))) (node (node (lf 1288081172555022350) (lf 1080980471888609364) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 48933703852103) (lf 116553870278720) (lf 48933703852103) (lf 48933703852103)) (node (lf 131957033582820) (lf 1130534359494672422) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440961) (lf 7674674287159932289060) (lf 3440961) (lf 3440961))) (node (node (lf 26941055131685) (lf 116553870213150) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 1135019264605536332) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 972891879123910736) (lf 62129856946225) (lf 62129856946225)) (node (lf 3309933) (lf 936856480001851440) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4764803079) (lf 1144008871808360492) (lf 4764803079) (lf 4764803079)) (node (lf 9002857885867424759956) (lf 1144008871808450604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810643) (lf 1130533257969762312) (lf 1810643) (lf 1810643)) (node (lf 1108019664322756792) (lf 8560117987306438590472) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1220629) (lf 139648916504640) (lf 1220629) (lf 1220629)) (node (lf 4228243487) (lf 1135002771931267118) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1130531059751780372) (lf 1990851) (lf 1990851)) (node (lf 3424531) (lf 7305649324896429572116) (lf 3424531) (lf 3424531))) (node (node (lf 6778429477) (lf 131948912312387) (lf 6778429477) (lf 6778429477)) (node (lf 99135164195684672269221896) (lf 131948912164928) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 110016382146554406048989228) (lf 138004279394352) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3457353) (lf 8781541981979301953572) (lf 3457353) (lf 3457353))) (node (node (lf 130303739076749) (lf 1135019264605519902) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 9372081008709192351820) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 1130533263338471512) (lf 132507192107241) (lf 132507192107241)) (node (lf 3375485) (lf 1062968266563715120) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7305658333200028598407) (lf 1135002771931029550) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362543157) (lf 810743594733699118) (lf 4362543157) (lf 4362543157)) (node (lf 6510321741) (lf 828747552983023628) (lf 6510321741) (lf 6510321741)) (node (lf 1139548160517701820) (lf 9002902895471056437256) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10256777031044682629126) (lf 131954482479176) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 46734412161093) (lf 98962489540660) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 1130531059885998102) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 7969732112650693017622) (lf 3522847) (lf 3522847))) (node (node (lf 3288653861) (lf 1144052854756982908) (lf 3288653861) (lf 3288653861)) (node (lf 100344827939109294114897932) (lf 1144046255204073536) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 1130531062167699512) (lf 139104127393965) (lf 139104127393965)) (node (lf 3391829) (lf 936839987327270950) (lf 3391829) (lf 3391829))) (node (node (lf 61026049810447) (lf 1135039055815114782) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002018649834406084) (lf 963886874932985940) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 1130537662861443182) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 107213926793246) (lf 7969930289725995352120) (lf 107213926793246) (lf 107213926793246))))) (node (node (node (node (lf 1597579) (lf 138546786885662) (lf 8707836089169320017990) (lf 1597579)) (node (lf 7583703085) (lf 9371756731943835041836) (lf 7583703085) (lf 7583703085)) (node (lf 122610110881991) (lf 85221278965768) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664461525) (lf 7674584199774221926408) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 918828891447050372) (lf 1144021519816441908) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466523) (lf 954858784151896110) (lf 1466523) (lf 1466523)) (node (lf 6375989279) (lf 738668412469018638) (lf 6375989279) (lf 6375989279)) (node (lf 1729451534465237088) (lf 882782497342357516) (lf 1729451534465237088) (lf 1729451534465237088))) (node (node (lf 14564139145) (lf 13087014990) (lf 14564139145) (lf 14564139145)) (node (lf 98531217785703672605851654) (lf 963869282746941492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 882796796832153638) (lf 16577847527) (lf 16577847527)) (node (lf 3408183) (lf 828752495148138532) (lf 3408183) (lf 3408183))) (node (node (lf 10920940896786848202788) (lf 1144009971319816222) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 100949364644900102929465358) (lf 1080981565829988424) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735727) (lf 1130517868967493702) (lf 140203907735727) (lf 140203907735727)) (node (lf 3514795) (lf 9002983976757023670310) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 918828892922937388) (lf 13221568645) (lf 13221568645)) (node (lf 93089501971846011145191444) (lf 1144008871808401452) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1549291054346960968) (lf 1130504670667014152) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16577896681) (lf 891787497708060680) (lf 16577896681) (lf 16577896681))) (node (node (lf 1712271) (lf 117653516083264) (lf 1712271) (lf 1712271)) (node (lf 1024061) (lf 1080959575597367342) (lf 1024061) (lf 1024061)) (node (lf 1892581) (lf 1071941932995690510) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 7969732108252646506510) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 1144030866671910996) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 138546787188800) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960523) (lf 101165472088112) (lf 7449960523) (lf 7449960523)) (node (lf 3178821) (lf 9002839860469435924516) (lf 3178821) (lf 3178821))) (node (node (lf 59926403964965) (lf 138546787123230) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396716473473078755400) (lf 8855392030659290234956) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584211025) (lf 1130531063778312272) (lf 7584211025) (lf 7584211025)) (node (lf 3285391) (lf 1098986069003108400) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764917767) (lf 95662344003630) (lf 4764917767) (lf 4764917767)) (node (lf 3825623079) (lf 9298113870836938735660) (lf 3825623079) (lf 3825623079)) (node (lf 1827027) (lf 1130537656016338952) (lf 1827027) (lf 1827027)) (node (lf 1040507) (lf 7674728314962298044424) (lf 1040507) (lf 1040507))) (node (node (lf 5704687637) (lf 112163272884296) (lf 5704687637) (lf 5704687637)) (node (lf 17047216302) (lf 9372080992216517935150) (lf 17047216302) (lf 17047216302)) (node (lf 7315726437) (lf 1130538756333289492) (lf 7315726437) (lf 7315726437)) (node (lf 3277079) (lf 747678905225494548) (lf 3277079) (lf 3277079))) (node (node (lf 810742502000967812) (lf 138546787385411) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13758980235) (lf 116554675683392) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873069) (lf 138004682096688) (lf 132507057873069) (lf 132507057873069)) (node (lf 3391821) (lf 9002947946860493013028) (lf 3391821) (lf 3391821))) (node (node (lf 1062952877763674252) (lf 138546787237918) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610181) (lf 1135023662652096590) (lf 64327403610181) (lf 64327403610181)) (node (lf 1085498367919587536) (lf 1062977065811017832) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3473789) (lf 1108015258624950320) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1122437) (lf 98960543318068) (lf 1122437) (lf 1122437)) (node (lf 1515701) (lf 7896017207143898185774) (lf 1515701) (lf 1515701)) (node (lf 8389369941) (lf 891797947766325260) (lf 8389369941) (lf 8389369941)) (node (lf 115457101795695841518534718) (lf 8560262102494514708488) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1237141) (lf 112163272900684) (lf 1237141) (lf 1237141)) (node (lf 97926681079912863791333380) (lf 918833285265195060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 747687706351681572) (lf 16443547845) (lf 16443547845)) (node (lf 3408169) (lf 1044917583901753366) (lf 3408169) (lf 3408169))) (node (node (lf 3825606695) (lf 810742494416699422) (lf 3825606695) (lf 3825606695)) (node (lf 114912724033677) (lf 963882476215304264) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368015970476) (lf 891820488761327684) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3359063) (lf 1098969576328527910) (lf 3359063) (lf 3359063))) (node (node (lf 91277957880799342247591950) (lf 783720897457799212) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 9003002017000365523092) (lf 1080980466318442580) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 639585917098639368) (lf 68727329169461) (lf 68727329169461)) (node (lf 4295254046) (lf 9002983986652628320312) (lf 4295254046) (lf 4295254046)))))) (node (node (node (node (node (lf 155655) (lf 4832387102) (lf 8560181070686570725444) (lf 155655)) (node (lf 1071961176664260774) (lf 783720899605282860) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254343) (lf 9372081013107238862932) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549875) (lf 7969660047360073564168) (lf 16980549875) (lf 16980549875))) (node (node (lf 1155085) (lf 963869282075697204) (lf 1155085) (lf 1155085)) (node (lf 11585104751533025017898) (lf 95662343979054) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 14832804045) (lf 1044920335097200652) (lf 14832804045) (lf 14832804045)) (node (lf 9408965512754617893054) (lf 9003074032256896827400) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12416376969) (lf 112156629106755) (lf 12416376969) (lf 12416376969)) (node (lf 1026937276964839618) (lf 9298077846437966217268) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7986815079) (lf 891802896575283236) (lf 7986815079) (lf 7986815079)) (node (lf 3506477) (lf 7305739397988488773654) (lf 3506477) (lf 3506477))) (node (node (lf 7046750217) (lf 94564442800158) (lf 7046750217) (lf 7046750217)) (node (lf 8707854109071898132620) (lf 117653516173384) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856700463) (lf 972885282054144068) (lf 62129856700463) (lf 62129856700463)) (node (lf 3277145) (lf 8560118003799113007142) (lf 3277145) (lf 3277145)))) (node (node (node (lf 872488965) (lf 139651063988254) (lf 8781695132953935151192) (lf 872488965)) (node (lf 434227) (lf 963864884029161516) (lf 434227) (lf 434227)) (node (lf 9076798002144061571222) (lf 1130481580922486792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800679) (lf 747672308155727880) (lf 8523800679) (lf 8523800679))) (node (node (lf 43433863667727) (lf 112155286855744) (lf 43433863667727) (lf 43433863667727)) (node (lf 9224227824150015983770) (lf 1144009971320029230) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332555800657) (lf 828747553117241358) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195139) (lf 8560262104693537964044) (lf 3195139) (lf 3195139))) (node (node (lf 6241296397) (lf 138551552344142) (lf 6241296397) (lf 6241296397)) (node (lf 126457193447558) (lf 1135006070466150452) (lf 126457193447558) (lf 126457193447558)) (node (lf 15503777959) (lf 1130517866820010022) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 1044925280483147812) (lf 3440955) (lf 3440955))) (node (node (lf 7181033515) (lf 98962489376798) (lf 7181033515) (lf 7181033515)) (node (lf 53331750412365) (lf 139646433230920) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374702) (lf 1130531063107223622) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3178857) (lf 972878680487821360) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221666949) (lf 963877534184423468) (lf 13221666949) (lf 13221666949)) (node (lf 134702322573477) (lf 8855355984270085161004) (lf 134702322573477) (lf 134702322573477)) (node (lf 761939) (lf 936833943771676680) (lf 761939) (lf 761939)) (node (lf 16443580633) (lf 1071931485487235080) (lf 16443580633) (lf 16443580633))) (node (node (lf 114358739894408) (lf 13087014976) (lf 114358739894408) (lf 114358739894408)) (node (lf 532543) (lf 9298113871936450363438) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 85222083657748) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 7969741115451901263886) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 1080981565829988419) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 112156629106752) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224444023324234301610) (lf 108862053597232) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 8560172045895129923620) (lf 3342661) (lf 3342661))) (node (node (lf 90671650296583557193433100) (lf 131948912115742) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5704933395) (lf 9298122895628379537484) (lf 5704933395) (lf 5704933395)) (node (lf 62129722695729) (lf 1098992668690514000) (lf 62129722695729) (lf 62129722695729)) (node (lf 3309941) (lf 1071965570347876400) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13355786375) (lf 954870335063883822) (lf 13355786375) (lf 13355786375)) (node (lf 7986372631) (lf 9371909854331165917228) (lf 7986372631) (lf 7986372631)) (node (lf 2056403) (lf 698139315498287116) (lf 2056403) (lf 2056403)) (node (lf 2072701) (lf 9002893888271801679880) (lf 2072701) (lf 2072701))) (node (node (lf 14295408773) (lf 116553870278691) (lf 14295408773) (lf 14295408773)) (node (lf 614467) (lf 963869282075672628) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1130511268676403222) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 9076861015148939018260) (lf 3490077) (lf 3490077))) (node (node (lf 385063) (lf 1135039058432458864) (lf 385063) (lf 385063)) (node (lf 59928820162573) (lf 1080981565829988416) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 882806692436803640) (lf 132507057823949) (lf 132507057823949)) (node (lf 3539279) (lf 9002983975657512042532) (lf 3539279) (lf 3539279))) (node (node (lf 26941189349391) (lf 117654187327518) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762089264516544363790356) (lf 1144031961552699470) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132506990739664) (lf 1130537662458789992) (lf 132506990739664) (lf 132506990739664)) (node (lf 3441023) (lf 8707746009480191049784) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 116553870237726) (lf 8707836088069808390212) (lf 1204357)) (node (lf 3288719405) (lf 810742495222071340) (lf 3288719405) (lf 3288719405)) (node (lf 65426781003799) (lf 9298239994716249522262) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576181) (lf 7305586267904576503816) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5167751181) (lf 98962489499700) (lf 5167751181) (lf 5167751181)) (node (lf 1548443) (lf 963865983540789294) (lf 1548443) (lf 1548443)) (node (lf 6510338127) (lf 1071941932861472780) (lf 6510338127) (lf 6510338127)) (node (lf 8523751521) (lf 6125057699778824273932) (lf 8523751521) (lf 8523751521))) (node (node (lf 1777813) (lf 1144026463994478659) (lf 1777813) (lf 1777813)) (node (lf 8412670172895966150788) (lf 98962489589812) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927751) (lf 1062939682415673380) (lf 7449927751) (lf 7449927751)) (node (lf 3326257) (lf 6789149506826970382372) (lf 3326257) (lf 3326257))) (node (node (lf 3825508361) (lf 810743593928343582) (lf 3825508361) (lf 3825508361)) (node (lf 61028331806791) (lf 139646433083464) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438094895) (lf 1062957274601717828) (lf 69826438094895) (lf 69826438094895)) (node (lf 3473755) (lf 8707745999584586399782) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409392645) (lf 94562295316515) (lf 9076897092324469669996) (lf 1409392645)) (node (lf 16308920467) (lf 1144008871808335916) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 1130485978969063432) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 7674593206973476683784) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 5235040320) (lf 11745222791) (lf 11745222791)) (node (lf 532541) (lf 918829987938271278) (lf 532541) (lf 532541)) (node (lf 876645) (lf 1130512367651176462) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 6051207674188580175886) (lf 3285391) (lf 3285391))) (node (node (lf 1279072875734794252) (lf 116554675683395) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 48933166964805) (lf 9372080995515052818484) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960349040712) (lf 1062940781927301158) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3350935) (lf 1107975676205858852) (lf 3350935) (lf 3350935))) (node (node (lf 11745452171) (lf 4832362526) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192783) (lf 963882476215320652) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 1098987171132375110) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178861) (lf 1098979471933243440) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1006706695) (lf 1080958476085649452) (lf 1006706695) (lf 1006706695)) (node (lf 134702322458773) (lf 94564443078700) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007699) (lf 1044920334828765192) (lf 1007699) (lf 1007699)) (node (lf 135256306680024) (lf 7305739390291907379208) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 5570224147) (lf 138549404860480) (lf 5570224147) (lf 5570224147)) (node (lf 516143) (lf 9298122879135705120814) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 1130517865612050452) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 9076861011850404134926) (lf 3293453) (lf 3293453))) (node (node (lf 3557138469) (lf 1144031961552699459) (lf 3557138469) (lf 3557138469)) (node (lf 48933703852041) (lf 116553870327872) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129722466349) (lf 118757658394672) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260743) (lf 7969885242734605287460) (lf 3260743) (lf 3260743))) (node (node (lf 90673421238057828838834188) (lf 963882476215304222) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16309215443) (lf 1144026463994642508) (lf 16309215443) (lf 16309215443)) (node (lf 7584161841) (lf 1044953871208480856) (lf 7584161841) (lf 7584161841)) (node (lf 3449251) (lf 1044949469739221040) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208417415) (lf 1080959579020197934) (lf 11208417415) (lf 11208417415)) (node (lf 11437512784544570687510) (lf 9298239971626505338924) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 9224371956932425629850) (lf 1130494775330652172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703836) (lf 8560181037701221892104) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2080563219) (lf 117653516124227) (lf 2080563219) (lf 2080563219)) (node (lf 1663171) (lf 1144013269854847028) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1130517865746268182) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 7231862349700968775702) (lf 3440927) (lf 3440927))) (node (node (lf 126455515504802) (lf 1144046255204073539) (lf 126455515504802) (lf 126455515504802)) (node (lf 100344827885064449117683724) (lf 138546787385408) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057627309) (lf 936849887965347896) (lf 132507057627309) (lf 132507057627309)) (node (lf 3277139) (lf 828753594659766310) (lf 3277139) (lf 3277139))) (node (node (lf 61026184060943) (lf 131948912312350) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510599237829) (lf 1135039055815114830) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986896979) (lf 1130534364192292972) (lf 7986896979) (lf 7986896979)) (node (lf 3178881) (lf 8560181064089500958776) (lf 3178881) (lf 3178881))))) (node (node (node (node (lf 1597575) (lf 131952334995486) (lf 7969930297422576746566) (lf 1597575)) (node (lf 7583703087) (lf 810742497369554988) (lf 7583703087) (lf 7583703087)) (node (lf 103367511432038939215151126) (lf 1144046255204073568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547861) (lf 6789140484234552836104) (lf 16443547861) (lf 16443547861))) (node (node (lf 11610988677) (lf 1135006070465912884) (lf 11610988677) (lf 11610988677)) (node (lf 1564827) (lf 1144009971319963694) (lf 1564827) (lf 1564827)) (node (lf 8523604055) (lf 1130538755796418572) (lf 8523604055) (lf 8523604055)) (node (lf 8389533761) (lf 7969732107153134878732) (lf 8389533761) (lf 8389533761))) (node (node (lf 1515657) (lf 117660831105102) (lf 1515657) (lf 1515657)) (node (lf 47833655336967) (lf 954862083492184116) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577798375) (lf 91267719888934) (lf 16577798375) (lf 16577798375)) (node (lf 3473717) (lf 8560036937906308562980) (lf 3473717) (lf 3473717))) (node (node (lf 7046897713) (lf 95663954444318) (lf 7046897713) (lf 7046897713)) (node (lf 61028197523471) (lf 1135023662652096584) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090799) (lf 1130537660042870852) (lf 132507192090799) (lf 132507192090799)) (node (lf 3375457) (lf 8560262118987189125158) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 94568939323436) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864357) (lf 94564443029548) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287332425) (lf 85221278351368) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310421719) (lf 9002758780282980319240) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14026924173) (lf 116561319460928) (lf 14026924173) (lf 14026924173)) (node (lf 8389107765) (lf 954858784151945262) (lf 8389107765) (lf 8389107765)) (node (lf 843811) (lf 1130531059349127182) (lf 843811) (lf 843811)) (node (lf 3350935) (lf 7231862345302922264590) (lf 3350935) (lf 3350935))) (node (node (lf 1288081174635470870) (lf 1135023662652096579) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 57729796874311) (lf 117653516124224) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 1098969578946330662) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 7969822192339821985828) (lf 3506497) (lf 3506497))) (node (node (lf 26941055131661) (lf 117653516058654) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 1144026463994495052) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211049) (lf 972891876976427088) (lf 7584211049) (lf 7584211049)) (node (lf 3342701) (lf 972885277557686320) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1543626759) (lf 810743594935025710) (lf 1543626759) (lf 1543626759)) (node (lf 9002839869819446395028) (lf 7896161321232462676012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810635) (lf 1071941932593037320) (lf 1810635) (lf 1810635)) (node (lf 135255501242552) (lf 8707691939896383438856) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 3556941843) (lf 139646432993344) (lf 3556941843) (lf 3556941843)) (node (lf 8523341871) (lf 1144009971320225838) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 1062934734143586324) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 7674584206371291693076) (lf 3195157) (lf 3195157))) (node (node (lf 88255274414894044026257412) (lf 131954482479200) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302231115) (lf 138546787237952) (lf 5302231115) (lf 5302231115)) (node (lf 110016824881924623227781164) (lf 129752774836272) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3162443) (lf 7969930278730879074340) (lf 3162443) (lf 3162443))) (node (node (lf 846771849111306380) (lf 117653516173342) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972369477) (lf 963886874261880910) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192107217) (lf 1130534362850115672) (lf 132507192107217) (lf 132507192107217)) (node (lf 3391869) (lf 1071975465952673840) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1122313) (lf 1135014320159031342) (lf 1122313) (lf 1122313)) (node (lf 466997) (lf 7527082325669036064814) (lf 466997) (lf 466997)) (node (lf 8389402717) (lf 1130504670935449612) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 9076689871766028861448) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14429642899) (lf 138551552344136) (lf 14429642899) (lf 14429642899)) (node (lf 42336097181701) (lf 1080962874132201524) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443613413) (lf 1062934734277804054) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 8560027923010472411158) (lf 3178789) (lf 3178789))) (node (node (lf 3825524773) (lf 1144052852273938499) (lf 3825524773) (lf 3825524773)) (node (lf 114912724082885) (lf 1144052852273938496) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368016167116) (lf 1062950677531951160) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3424597) (lf 972868784883105830) (lf 3424597) (lf 3424597))) (node (node (lf 61026049777679) (lf 1144046255204073502) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117540287063797563540) (lf 8855401042256591503444) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 1130538762775740532) (lf 2007157) (lf 2007157)) (node (lf 95660598911006) (lf 8707800052675719594040) (lf 95660598911006) (lf 95660598911006))))) (node (node (node (node (lf 1335443) (lf 138549404860446) (lf 9076861042636729712710) (lf 1335443)) (node (lf 62126769446957) (lf 94562832351276) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804250415303) (lf 108862054031430) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461493) (lf 7969732104954111623176) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171471) (lf 10939334720) (lf 1171471) (lf 1171471)) (node (lf 2056371) (lf 963865983540854830) (lf 2056371) (lf 2056371)) (node (lf 8523603999) (lf 747682759824424974) (lf 8523603999) (lf 8523603999)) (node (lf 1729451534465237056) (lf 972854491231944716) (lf 1729451534465237056) (lf 1729451534465237056))) (node (node (lf 972878684649324680) (lf 131948912164931) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 98531217821732469624815622) (lf 8855401024664405458996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1130511269750145062) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 882795691481890852) (lf 3424567) (lf 3424567))) (node (node (lf 1400875) (lf 98960341893150) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 1135024762163740744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485231) (lf 972886381565771846) (lf 140203773485231) (lf 140203773485231)) (node (lf 3539297) (lf 9076861025044543668262) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000375941) (lf 918841537910636588) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025198314593337380) (lf 918828887218683948) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384981) (lf 882790748243132424) (lf 14564384981) (lf 14564384981)) (node (lf 16577896633) (lf 936823494652854280) (lf 16577896633) (lf 16577896633))) (node (node (lf 1155209) (lf 117660831105088) (lf 1155209) (lf 1155209)) (node (lf 12685058221) (lf 1135002771931119662) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1130534357884059662) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 8560027918612425900046) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 117658683703382) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 139646433034304) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960491) (lf 101163324604464) (lf 7449960491) (lf 7449960491)) (node (lf 3195205) (lf 9076626836764408348708) (lf 3195205) (lf 3195205))) (node (node (lf 26941055082509) (lf 139646432968734) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948557) (lf 9298113888429124780108) (lf 16174948557) (lf 16174948557)) (node (lf 7584210993) (lf 1062963871671484496) (lf 7584210993) (lf 7584210993)) (node (lf 3309935) (lf 936857579513495600) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4765048839) (lf 918841538044854318) (lf 4765048839) (lf 4765048839)) (node (lf 4228325399) (lf 9371900847131911159852) (lf 4228325399) (lf 4228325399)) (node (lf 1827019) (lf 1107970729612066824) (lf 1827019) (lf 1827019)) (node (lf 2072827) (lf 7969876220142187741192) (lf 2072827) (lf 2072827))) (node (node (lf 10182981059645083369476) (lf 5235081251) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362543153) (lf 98960878862388) (lf 4362543153) (lf 4362543153)) (node (lf 7852597349) (lf 738675561106538518) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 828743699055116308) (lf 3375389) (lf 3375389))) (node (node (lf 1026919682631049378) (lf 138551552344160) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1679437) (lf 1080980466318344256) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 134150821412912) (lf 139104127639757) (lf 139104127639757)) (node (lf 3457357) (lf 9076734923155465437220) (lf 3457357) (lf 3457357))) (node (node (lf 8707709974640019669132) (lf 116554675683358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 1144030862041055310) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124990184) (lf 1130533264412213352) (lf 132507124990184) (lf 132507124990184)) (node (lf 3539325) (lf 7305793459875714990136) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1006739467) (lf 107214463828020) (lf 1006739467) (lf 1006739467)) (node (lf 499755) (lf 810743596881182766) (lf 499755) (lf 499755)) (node (lf 761941) (lf 1130512367516958732) (lf 761941) (lf 761941)) (node (lf 1148555360443678942) (lf 8707836055084459556872) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10134659209) (lf 954875276826345539) (lf 10134659209) (lf 10134659209)) (node (lf 97926681115941660810297348) (lf 7822338320538517733428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 90170355744804) (lf 16443547813) (lf 16443547813)) (node (lf 3244331) (lf 1062931982679670806) (lf 3244331) (lf 3244331))) (node (node (lf 3288653833) (lf 94562295316510) (lf 3288653833) (lf 3288653833)) (node (lf 130305886822541) (lf 112156629106760) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 891820486613844036) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3408215) (lf 1107976775717486630) (lf 3408215) (lf 3408215))) (node (node (lf 91277957943850287122169870) (lf 7527055302971760164908) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002018649834291348) (lf 1135023662652194900) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13724936101522781798484) (lf 666607514862911496) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 10939269150) (lf 9003074058645175894072) (lf 10939269150) (lf 10939269150)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112161125400606) (lf 7969930296323065118788) (lf 77978150488493595035746308)) (node (lf 1071952929991475342) (lf 8855220876281263800364) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106488855) (lf 1080981565830070358) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662549) (lf 675614714117668872) (lf 16443662549) (lf 16443662549))) (node (node (lf 3020005387) (lf 963877534721294388) (lf 3020005387) (lf 3020005387)) (node (lf 1564861) (lf 918829986595995694) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 1130531059214909452) (lf 16980353237) (lf 16980353237)) (node (lf 8523849841) (lf 9076861008551869251592) (lf 8523849841) (lf 8523849841))) (node (node (lf 14563860617) (lf 112163273048140) (lf 14563860617) (lf 14563860617)) (node (lf 954875284410613892) (lf 9371864822732938641460) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047274567) (lf 1130512369127571492) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 7305793441184017317910) (lf 3359023) (lf 3359023))) (node (node (lf 3825606693) (lf 1080958476085461022) (lf 3825606693) (lf 3825606693)) (node (lf 8707854107422429315212) (lf 6443089992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324303) (lf 1130522266879852612) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359067) (lf 7305793449980110340134) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 783720904101576748) (lf 9076861052532334362712) (lf 1409359877)) (node (lf 417811) (lf 94564442964012) (lf 417811) (lf 417811)) (node (lf 9076770979996205891734) (lf 698139315229851656) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 6789149491433807593480) (lf 8523800663) (lf 8523800663))) (node (node (lf 9961448981879698046982) (lf 112163272884288) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548349) (lf 918829986730311726) (lf 1548349) (lf 1548349)) (node (lf 6510288977) (lf 882790748645785614) (lf 6510288977) (lf 6510288977)) (node (lf 3219847) (lf 8707836057283482812428) (lf 3219847) (lf 3219847))) (node (node (lf 156134677839884) (lf 139651063988302) (lf 156134677839884) (lf 156134677839884)) (node (lf 1035945575395639430) (lf 1144013269855109172) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 1130522264866586662) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473723) (lf 1062939679261065252) (lf 3473723) (lf 3473723))) (node (node (lf 90068884478223274941366282) (lf 1080962874132037662) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434573) (lf 1135039055815114824) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144046262788341934) (lf 1062958374113345606) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3211625) (lf 1044936275599491120) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221798021) (lf 94568939520044) (lf 13221798021) (lf 13221798021)) (node (lf 103916265447589) (lf 9371864818334892130348) (lf 103916265447589) (lf 103916265447589)) (node (lf 761931) (lf 1130517864806744072) (lf 761931) (lf 761931)) (node (lf 16443580601) (lf 1098953083654111240) (lf 16443580601) (lf 16443580601))) (node (node (lf 1204243) (lf 131952334995520) (lf 1204243) (lf 1204243)) (node (lf 4362592303) (lf 9371900848231422787630) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 891797948303196180) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 828740400520232974) (lf 3178765) (lf 3178765))) (node (node (lf 1400995) (lf 1080981571400237142) (lf 1400995) (lf 1400995)) (node (lf 48933166948361) (lf 1080976068271767616) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 138001997414448) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 8707745998485074772004) (lf 3162439) (lf 3162439))) (node (node (lf 90673421238059478307651620) (lf 138546787188766) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102158438002440724053245970) (lf 9371909871923351961676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584194641) (lf 1130537660848177232) (lf 7584194641) (lf 7584194641)) (node (lf 3211639) (lf 1098987168514752560) (lf 3211639) (lf 3211639)))) (node (node (node (lf 10134610055) (lf 95663954444323) (lf 10134610055) (lf 10134610055)) (node (lf 7986274327) (lf 1080958476085887020) (lf 7986274327) (lf 7986274327)) (node (lf 1728667) (lf 1130484879725854732) (lf 1728667) (lf 1728667)) (node (lf 8389566573) (lf 9076680864566774104072) (lf 8389566573) (lf 8389566573))) (node (node (lf 14295670933) (lf 116553870278723) (lf 14295670933) (lf 14295670933)) (node (lf 680003) (lf 98962489475124) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 891797948437413910) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 6125057705276382412822) (lf 3522845) (lf 3522845))) (node (node (lf 319495) (lf 1135039055815114819) (lf 319495) (lf 319495)) (node (lf 59928551661581) (lf 1135024762163740736) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 1130511270958104632) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178833) (lf 9076770951952484466724) (lf 3178833) (lf 3178833))) (node (node (lf 61026184060971) (lf 1080981565829988382) (lf 61026184060971) (lf 61026184060971)) (node (lf 102762974726248130400632852) (lf 131948912312398) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 1108013062084804712) (lf 1990771) (lf 1990771)) (node (lf 3473791) (lf 9002893914660080746552) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335429) (lf 10939531294) (lf 8781623064364780814404) (lf 1335429)) (node (lf 35737416622125) (lf 7527082324569524437036) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426780905495) (lf 9372026971011221946454) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549861) (lf 8559964864919107715080) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887797121270128132100) (lf 1080962877555081268) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056381) (lf 95663954591790) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 1130534357749841932) (lf 8523620447) (lf 8523620447)) (node (lf 8523751489) (lf 738667307924226060) (lf 8523751489) (lf 8523751489))) (node (node (lf 12416360585) (lf 1144026468625399884) (lf 12416360585) (lf 12416360585)) (node (lf 1630279) (lf 1080962874132250676) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1071946881670430756) (lf 7986798663) (lf 7986798663)) (node (lf 3375413) (lf 7305658340891777351716) (lf 3375413) (lf 3375413))) (node (node (lf 7046897701) (lf 95661806960670) (lf 7046897701) (lf 7046897701)) (node (lf 44535523106831) (lf 963886874261880904) (lf 44535523106831) (lf 44535523106831)) (node (lf 110621361578709332567834670) (lf 1130533261996294212) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3490139) (lf 7969885243834116915238) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483134469) (lf 94568939257900) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 918828887084433452) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 738675560167014408) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 7969741112153366380552) (lf 17114783975) (lf 17114783975))) (node (node (lf 95667109314694) (lf 13086867520) (lf 95667109314694) (lf 95667109314694)) (node (lf 8389140541) (lf 8855355985369596788782) (lf 8389140541) (lf 8389140541)) (node (lf 942181) (lf 936833944174329870) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 6125057700878335901710) (lf 3293443) (lf 3293443))) (node (node (lf 34636696838159) (lf 116561319559252) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729259987013) (lf 112155286896704) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 1130533259983028262) (lf 16175145191) (lf 16175145191)) (node (lf 3375425) (lf 7231952429390097743908) (lf 3375425) (lf 3375425))) (node (node (lf 15772016811) (lf 112155286831134) (lf 15772016811) (lf 15772016811)) (node (lf 53331750395977) (lf 112156629123148) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211053) (lf 1130537660177088582) (lf 7584211053) (lf 7584211053)) (node (lf 3195245) (lf 1107986671322202160) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1543577607) (lf 1080971124496269356) (lf 1543577607) (lf 1543577607)) (node (lf 6936804533563976614036) (lf 1080958476085739564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696389844770111562) (lf 1130531058946473992) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 135256306679992) (lf 7674674271766769500168) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10109185075051545919507) (lf 138546787147840) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 516127) (lf 9371909855430677545006) (lf 516127) (lf 516127)) (node (lf 1925315) (lf 1130522263658627092) (lf 1925315) (lf 1925315)) (node (lf 3211535) (lf 738671705970737172) (lf 3211535) (lf 3211535))) (node (node (lf 3020201989) (lf 1144031966183538774) (lf 3020201989) (lf 3020201989)) (node (lf 57729796874249) (lf 117653516173376) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 138003205521456) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293511) (lf 8560181053094384680996) (lf 3293511) (lf 3293511))) (node (node (lf 90673421238059478307602444) (lf 112156629106718) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134419) (lf 9298239989218691383372) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 1130531064315183192) (lf 62129454063665) (lf 62129454063665)) (node (lf 3187075) (lf 1098992666072973360) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 1080959575597277230) (lf 13355901063) (lf 13355901063)) (node (lf 11437512784544167936022) (lf 9372026947921477763116) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1810525) (lf 85221546786828) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703804) (lf 8707754990291166740488) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2080563207) (lf 117660831105096) (lf 2080563207) (lf 2080563207)) (node (lf 1728707) (lf 918833285130944564) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1130522263792844822) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 7305649325995941199894) (lf 3473695) (lf 3473695))) (node (node (lf 126455045701766) (lf 1144046259834699888) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939109294114947084) (lf 139646433230912) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 1130517868027969592) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342675) (lf 882796790993518630) (lf 3342675) (lf 3342675))) (node (node (lf 25841409253391) (lf 138546787385374) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704738771141) (lf 1144046255204073550) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 1099008061853302892) (lf 16577896691) (lf 16577896691)) (node (lf 3211649) (lf 8707755016679445807160) (lf 3211649) (lf 3211649))))) (node (node (node (node (lf 1204363) (lf 131948912074782) (lf 8560226107782356140102) (lf 1204363)) (node (lf 62126769446959) (lf 8855247897879028072492) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038389123694614) (lf 1144052852273938528) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443547829) (lf 7231862342004387381256) (lf 16443547829) (lf 16443547829))) (node (node (lf 13758472325) (lf 1144013272338382900) (lf 13758472325) (lf 13758472325)) (node (lf 2056383) (lf 918829986596061230) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 1130485979371716622) (lf 6376054815) (lf 6376054815)) (node (lf 8389402689) (lf 8707601870102859120652) (lf 8389402689) (lf 8389402689))) (node (node (lf 1777801) (lf 10939531342) (lf 1777801) (lf 1777801)) (node (lf 98531217821735768226848834) (lf 8855392017465150701620) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257863) (lf 137999849750566) (lf 15638257863) (lf 15638257863)) (node (lf 3506485) (lf 9002758795676143108132) (lf 3506485) (lf 3506485))) (node (node (lf 7046832137) (lf 1080959575597105182) (lf 7046832137) (lf 7046832137)) (node (lf 100949364644900102929465414) (lf 1144030862041055304) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735783) (lf 1130538759554515012) (lf 140203907735783) (lf 140203907735783)) (node (lf 3408225) (lf 8707836071577133973542) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 107213927022636) (lf 10000343173) (lf 10000343173)) (node (lf 64325255864341) (lf 1080958476085690412) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549287205854937160) (lf 137997836484616) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 140204310323415) (lf 828737101985349640) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1171593) (lf 117653516058659) (lf 1171593) (lf 1171593)) (node (lf 499757) (lf 963865983540903982) (lf 499757) (lf 499757)) (node (lf 876611) (lf 1062934733740933134) (lf 876611) (lf 876611)) (node (lf 3449251) (lf 7305649321597894688782) (lf 3449251) (lf 3449251))) (node (node (lf 1288081174635470862) (lf 1135023667417153620) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 44535120453641) (lf 6443040832) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 1130537658029604902) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 8560118002699601379364) (lf 3522881) (lf 3522881))) (node (node (lf 59926672416811) (lf 6442975262) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396716465226540220488) (lf 7896161338824648720460) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856913489) (lf 1130522267685158992) (lf 62129856913489) (lf 62129856913489)) (node (lf 3162479) (lf 1044942872669356080) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2617368583) (lf 95668450885678) (lf 2617368583) (lf 2617368583)) (node (lf 9002857884217955877012) (lf 954857685445673004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 1130534357481406472) (lf 2056413) (lf 2056413)) (node (lf 134155989614776) (lf 9002839845076273135624) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 5704425491) (lf 139651063988288) (lf 5704425491) (lf 5704425491)) (node (lf 8523341855) (lf 9298239972726016966702) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 1130533258775068692) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 7969732111551181389844) (lf 3277077) (lf 3277077))) (node (node (lf 99517413499013) (lf 138546787385379) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291179273090748661770) (lf 139646433083456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091627) (lf 138004547862576) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342667) (lf 8560226089090658467876) (lf 3342667) (lf 3342667))) (node (node (lf 1062952877763674276) (lf 6443089950) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933972369429) (lf 116554675683406) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192074449) (lf 1130537661385048152) (lf 132507192074449) (lf 132507192074449)) (node (lf 3416479) (lf 1098997064119550000) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989884648439812) (lf 1144009973803499566) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 532537) (lf 810743595673223214) (lf 532537) (lf 532537)) (node (lf 794717) (lf 882790748511567884) (lf 794717) (lf 794717)) (node (lf 2089087) (lf 7969930263337716285448) (lf 2089087) (lf 2089087))) (node (node (lf 14429642887) (lf 139646433034307) (lf 14429642887) (lf 14429642887)) (node (lf 97926681115943860034904130) (lf 1135006070465953844) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 1130534358420930582) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 747680004737122326) (lf 3227941) (lf 3227941))) (node (node (lf 2617548809) (lf 1144052856904466556) (lf 2617548809) (lf 2617548809)) (node (lf 121510062301381) (lf 112155421147208) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298240007368016167084) (lf 1071957876786708536) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3490133) (lf 1044926379994775590) (lf 3490133) (lf 3490133))) (node (node (lf 91276186993368266130636814) (lf 1144052852273938462) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9003002018649834406036) (lf 9298122900026426048596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415221) (lf 6051162634893771505672) (lf 68727329415221) (lf 68727329415221)) (node (lf 95662008287262) (lf 9002947957855609290808) (lf 95662008287262) (lf 95662008287262))))) (node (node (node (node (lf 1597587) (lf 138546787147806) (lf 8560262142076933308496) (lf 1597587)) (node (lf 7583834161) (lf 918828887084367916) (lf 7583834161) (lf 7583834161)) (node (lf 119311441649815) (lf 698134917183275016) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664330421) (lf 8560027915313891016712) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 43432789794827) (lf 4832387136) (lf 43432789794827) (lf 43432789794827)) (node (lf 1400987) (lf 95663954657326) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 1130494775464869902) (lf 17114587351) (lf 17114587351)) (node (lf 1729450434148171840) (lf 1098955282677366796) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 1269907) (lf 131954482479182) (lf 1269907) (lf 1269907)) (node (lf 98531217821735768159698950) (lf 9298122882434240004148) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 891803996086911014) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 891802890870849572) (lf 3506487) (lf 3506487))) (node (node (lf 3154485291) (lf 918833285130780702) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644899552838074382) (lf 1144031961552699464) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773452463) (lf 972886379418288198) (lf 140203773452463) (lf 140203773452463)) (node (lf 3162467) (lf 882806686598234160) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11074117765) (lf 94568939372588) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593337364) (lf 7822338316140471222316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384981) (lf 1130511267736879112) (lf 14564384981) (lf 14564384981)) (node (lf 16577798361) (lf 972852292208689160) (lf 16577798361) (lf 16577798361))) (node (node (lf 14026907785) (lf 6442975267) (lf 14026907785) (lf 14026907785)) (node (lf 16980091061) (lf 7896161322331974303790) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 1130538755930636302) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 8781388847497343172622) (lf 3178761) (lf 3178761))) (node (node (lf 352291) (lf 117654187327555) (lf 352291) (lf 352291)) (node (lf 48933703852101) (lf 112155421147200) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960235) (lf 138001057775664) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 7305793448880598712356) (lf 3227973) (lf 3227973))) (node (node (lf 59926672416805) (lf 112155286896670) (lf 59926672416805) (lf 59926672416805)) (node (lf 16107839692) (lf 9371900864724097204300) (lf 16107839692) (lf 16107839692)) (node (lf 62129856716849) (lf 1130533262801600592) (lf 62129856716849) (lf 62129856716849)) (node (lf 3482023) (lf 972886377069330480) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 95668451000366) (lf 9597689991) (lf 9597689991)) (node (lf 3825524759) (lf 963864884700430380) (lf 3825524759) (lf 3825524759)) (node (lf 2056415) (lf 1130538755527983112) (lf 2056415) (lf 2056415)) (node (lf 2089211) (lf 8560172030501967134728) (lf 2089211) (lf 2089211))) (node (node (lf 12147925139) (lf 10939383880) (lf 12147925139) (lf 12147925139)) (node (lf 11806208975238779568176) (lf 918833285130879028) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 1130494776001740822) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 7305793440084505690132) (lf 3391773) (lf 3391773))) (node (node (lf 1026915284114751620) (lf 139648916504672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710733) (lf 1135023662652096576) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639725) (lf 138005084799024) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359055) (lf 8560262117887677497380) (lf 3359055) (lf 3359055))) (node (node (lf 1062952877763625100) (lf 1080980466318344222) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327403610133) (lf 117654187327566) (lf 64327403610133) (lf 64327403610133)) (node (lf 1085498367919587536) (lf 1071984265065775208) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3359103) (lf 7674728341350577111096) (lf 3359103) (lf 3359103)))) (node (node (node (lf 5033271307) (lf 107214463893556) (lf 5033271307) (lf 5033271307)) (node (lf 516139) (lf 8855247898978539700270) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 936833944040112140) (lf 8389369933) (lf 8389369933)) (node (lf 1148555360443678910) (lf 8781623031379431981064) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1237129) (lf 954875284275494988) (lf 1237129) (lf 1237129)) (node (lf 97926681115943859833552900) (lf 7896125296833490157620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 137999715532836) (lf 15369543845) (lf 15369543845)) (node (lf 3375405) (lf 1098960780235505686) (lf 3375405) (lf 3375405))) (node (node (lf 7046832167) (lf 918828887084204062) (lf 7046832167) (lf 7046832167)) (node (lf 8707854109071898132676) (lf 1080976068271767624) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007367613317292) (lf 1130512371275055172) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3424599) (lf 7231952430489609371686) (lf 3424599) (lf 3424599))) (node (node (lf 91277957943850287122137102) (lf 783720898397323308) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 1144030862041153620) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781667380) (lf 7231790284410349322248) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 4496818206) (lf 9076861034940148318264) (lf 4496818206) (lf 4496818206)))))))
set_option maxRecDepth 524288 in
private def p29589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cca848c49f21213cce7908061032a3cca852c0b70f8142263608076a0df0514291816c8e8f1d1c3e786bf00ed3d5e0a2906e9e83148485f47738fae1dca778c2e109be431a70dd04505bd1dfe171877e8f831f0479042fd85c20bf23e0ce1b032e01823bfc4070639107e227877f0f9a1e2a192c2eb0a4a107a185c07120c90186790830b1eae018428b82eb02fa0c9470d478580de4222185cf5700c2145c175830b1e210ff624283f6864b019419243198a2e0bac185c071064901867ab83fd0616386c03080631de23c4418c87c11e650c661fe830b0f0a386a185c3fd001200547a583191eae0cec1988f551e8213c4221830a8f5f1f443d743fd9e960c647ab83fd0c963d5419d81151c350ff67998f211eae05ec1fe4f5b89d20f8430047b98f921ee276ac1c109ca0d9c87c478389e20fc485247218fc21c8414243199eae43bc18c807100de3c4477887c100ca01c470d8f1103023cca18cd0ef1eae1e0c18c806100c63bc478887c18c82099c7ae40a7819200b405343199eae43bc70d90eb0f06012c036806906311e861ca90ff0d490c667a58ef11c363ae408c8f55080e0c640858ed48633009c064831900ed1e0e79987830f0b018c86147839e66386c3d08f331c361e14025801500da3bc47a58f550f06386a3c2cf330f0a01b43d0c1811e211e167998ef10c7e1e1236cc4ed0a7e174c2bc46a58a1a0e5418d43198d7e1f3c36c86c50e5a1d4436087d10d4a0b8c18e80f3063212d404f80068f071e843c18f5b0c761e161318f5c8f07101c17190df086e1e0c3c287d10f761f043a6831d095612cc13a86008f4313c42778f410f423d6a877d0ef1c363d5c87d86411eba44140828ef0a20b099c1fed0db1e210fe61fc845307f943ee79990db218743ec78840a78a22017409e82e300fa07a486186b30d4a1cb43e887510d9e0c7407880a6a2070ba41855101863643fe05486d10e9543f6231845d084143ee0bd8f2086fb0ba41be50f98a6e154a844c517211143de26484cb00410df6020837d061143d62d090f38c56135a878c05321a943be7ab90db21d51e8602790ee8e871f443d084b88d631ac43a150ef805642a4876c73d00ed43ae788817d1e41005e00b809aa1bf0f4c86f50e98a7e15e2873c1eb0b21439629f85a2a1c7174c28985a2a14b0ba485250e18ba6168a86fc3db07be3d048528ed4a1631b7c375473da1621cf286ec02b2151436e28c908aa1b31e5c25450d785d213c418550d585c6143c202831ca1a7002400a84fb07de0c2a868d05d0e9143363a790cd0a59433e26685a8a19b1e4c3d550a985c213a41ed82fc88530bac8544427884e116c21450cb80e241b2864c3c90849431e1ee82fca15713ec1f790aaa18b143c207831c864f14840328326a187015403e8006a1831a042d446d18f921b42190c2eb06411b6e3dd86da84b301ac192425584b20a2412a50bf883a0c823e3c4b90c521e843e887c68aff050c01f815a8af715fc25e857a8e071efc38147eb833e07f2395c7eb050a1ce439550bd84da1f9438ec7cd0e3942ee1e585f2a1731e9c85bc7d10f8142d6288831b85c60c6a3e1c7bb0f8542ce0a2851f09ad42c63e886c0a15f428c3b350ad869e0cd462147758f9a1dd2855c2e9215300ec18550a789ae19842f8846ca14b011418542fb85c20bea18bc2e3062d428e3e78746a14311642358380a13f0b8426f834105f5187e30f8670a13b0d54239836a86e70b4c052813686db0db422383728ceb197424386110ce9105620a909b8d6e1bb284cd09916de2dac3438b6ca133426460a868b182542663478695182d19ce2448672a12f050c01c84fd0496058284ac045060d1a9e00386a70d49424e32f862b0d02116c2f9509185b21a12847c4f1060942362798532a11705140b7508985d6107a843c4410ca9163e33c858ea10b12141c2508385d6145c19346ad8d5a1e1421b46858cbe1a1282bc2e90286011c01047c5879211b2002c1a903a90006002800120ad1b563e886d48f6f1f3c3db46b18d621f12840ccbd197611b283fc4ff008e0c2283ec7930e85415e06e9057086d1be628b9078883f107c19346b58d6a1be2041c121010541ee3dd878486470bac191507985d60c92838c525040941b617590708dd341b43745077873241d635c86ee8d07197c34150738d2626ea838c525064941be291816e82e305140b8506d8fc21e52835c0e101ca0082834c1a90411419e24283f486530bac194506585d614941945063828a14940b850618e7e1b2e3e486ca8ebf1f843af46d78f761b5a3d8c7c90f61415e82b86d4a0bf1974339505d8fa21cf23bdc7e10ef51d8e36f87968d731ae43b147018fae1c0235bc6b70efd416e21b90598e7a415e3e88782a0ab1c4c3e686e08cff197c33f50538e7a1f443d350518a7e15da827c7130f9a1f62826c1a90409412e25d84bd0b4141260a381490549411e0d481daa08b1cc436fc7d70dbd410e39887118fae1c42820c2ed05de11b281fc3c308291e7e0d482bd05491cde24181288b4f089413645a58b4a13142d346bd8d7a1cda351c6a30f3e12e281ec1fd0fce1c263df87088e0f1f84383503b87920fda3eac7d70fa940e639790378fc21ba2378c79b0de11f7e3f087dea06b02140ed5033857a075a35dc6bb0dc940c623b82ad025140be2a2829f08d9) (ReplayFast.packedGroup 6 0x3bae1c78059057a3f6c75481db00fa0a640d58e892056144c29985ab1d26404c174910309ae186484a4ed7a03a3b047b58039204e3f6c05b80c3017a3b348108ea900b20ccc1c78ed720523b9e279815e9daf141c2e7831b1d261d2c80987d78ed61f5c2564ed3816e3b323e7c38f0f9d3b067ed8115030e3ffa75fc0c320413af61ee82fc9d6f13fc0b04eb58526076a3a6c4ff02bd1ab6356874c9d6700e40ad438980ca1be21c1c38308aa0e223c9c2010f251dfe02d877e9d5f181426b4eab86ba15d2749c03106c63a2e1db87690ece4174851902e9d13016435281ed21fd326e0d784d6970b1e9c2964b7ba19a0c6a475c4c50ae92396829852c864f0c9c3dd48dd89ca01f401881c1011e418417d47e187ba10da3e6c4db0b8643323dfc4db0b8614b23ddc0310f991e6e27482fc8f1b3c8c2048f2c8e93099c79644a5807612862788308814f02f405344398f363cdc786817f1e35029e08b80a684bb0f845bc40f389560bea053c0a701fe0184079825d1d123ad47568ebb06c63afc75b840716f6042475583dd0db62e3a12ec061014e03cc07f825d1a0e0424252805508723d347a18e951dae0b8c1c7803100fa0d8c06488dd0d4e1aa43b486cb1e461284598443980aa018421c8f3f1d263b4c170803100fa0d8c06483dd05f21cec35088d911ca1b6e24283f508c60e02252ceef071e3bcc5c344a1876e0874047425d80c2029c07980ff04ba12842528f4d071e1eea252c4390f7d12867458ef51dde3bb4283838f00b200c478887cc88730e3c2038b84864f1dac39f425d81fe01941939065022a097421c8f6904ce3c5221cc4391e7a099c78644398306098c78c425d9dea3bac0c18ee681e71e4403290830fc23d0c1a08f5e814f045c07f80a71d5a3a243c680611d7603cc75e8d071d6e101c08a8eb3170a1e8c2898eb1215e05ec75740f39d5a326c75f8eb705c6016c203850711d60c743a4874d0db641ec21c84a1094a042408a8eab1d66032401680f30d4e097421b807f026e0f5c379844e9d7f3ab4032832720ca3b041338eae814f045c75f878d01fe01840848f0f071e2e1484f8b871de6101c2078ed71e463d9c0538515215e3c4a779c4a71de53c3e75f84f11a0e00ec1848109022a0d743c680ff00c23bbc7498f311da6015403e80c9005a42747a98513215e097c78750af80c6422a84ec8e111ba1a9c3b48f1f1662087c1db4ebf822e0454778878d01fe018475f87bb822a2e143df909d080e1eec79a509f9d16101c74a47bf822a1efa84ecef51dd606547744f5387220e3c7a94ef180ca0c8a683c06521051e3603c878d21b6045c3c6908300c204546838ef106663c8c0bd8f129a0f3cc41998f348f1b018484e80650f1934166828d0708d9427603083230f1b045c3c6502f85f612ac18d4f4f89da3d162e985329de33c3c798817b1e3d3b5632283fa9d7f0e3c3dfc7bf1e611f861a5833f1e891f5e1ae83b68fa3141c18d47cf8a0e173c18d90af07711f361b1909e8f9313dc18447bf9e3e06547a747bb9ebe065479147a3871e0e3475f478d8f1a3d3419a8f5e8f371e6c792817b1e291e6e0c181951e151e4e28f81708f231e447a6832b1e851e4619f83331e7d1e3e36b80068f1b0d2c1998f4e8f17017c83c47898cc640ba0b7c2e902dd1e1e2d98ed48eef0b8c862461f8cba187a3b7c3a5213919a632c866882ab04ec0aa42f785c20bda17cc2e105f10bfe17082fe863b0b8c18e467b8cb619ea18fc2e3063d1ce61a28ef08de71ce437946e78e721b9a394c79b0e511cb63cd87768d671cb4359470d8e5a1c32362c72d0d891abe3c986ae8e9f1e4c3a746cd8f261b323aec7bf0eb91d4e3df8752819f1f3406747138f9a1c4a393c7d70e4d1aae3eb86aa8eb71f5c3ad47558fc21d5238cc7e10e311c963dd8724834f1f240d3476b8f921daa364c7d10d911c8e3e787228d431f3c35044b98f4612e2227c791089d1db63c5844e8eaf1e3422747558f0e113a394c78f089d1c9e3c4844e878f1dbc1e347258eda0f1a1abc75706ad1c8e3aa8356850b1ca414246fd8e4a0a12369c72705091aae3918284834f1bf40d340cf8da6033a003c6ab000d1aa635480068d431a8400346af8d5e001a359c6b3000d42d628e83208d4b0164352432785d60c9a852c33b21e109661758258a12b198485d508f80ba42d2339c65d0ce50dce24d8372a11b0ba484a507f85d2423a7aec5192119034608f80d08be719842f9467d8cbe19f2340c65f0d0105b60a2816c82c3050c0b0415d828605720afc14302bd05ae0a2816a860f0ba4183430d85d20c322a2c6630a8919c632e86708cdf1974337466d8cba19b20adc14302b50c261748308860b0ba41824f5980da3d5a7a5c06d21b51f060389062895b0ba483f437b80b20174757416f86f60c22030c0611e9605bc02c84ac80c31f040304eb98b561682256d0a51d71077e256859083b3076414581de887742a482c843a9eab16b429647c18a4a1f04799c06520f13bc60198ef09e43147483c4f11a1a20c6a1bec4f706f91b9637282850f361ca23e5c5b90a5918a60318f5682df05bc030cf1100c205fc790416f80c23d2c28387c100c63d5c7ae8f331eaa0ce420290d50e9e1e4c3d587cb0f82018c7ab8f5d028a01840b7851f1eb216d433c852d095e18a2799c7c10236)) (q (ReplayFast.packedGroup 6 0x20f4010483f907e0d941b08c76907f31fc1b38d808fe30a7c08f82950242080c41487f3004220fc3f8916510751fce420883d0fe645960528ca706ce31828b1d16302e60624618516399f205f46175161a2c2062c0bf8cf8a2c3342c0b98d28a2bb0a3414f81db0242047c174802109864564235845906120e148ae84cb0986062c0b9879b1a514576090811f20ae33e405d8121023e0ba40109057052a453464c81e91051456e146829f03b6456408f81211a5a456c010814322b9456e146829f03b64564696915b22bb05cc686515b8982057a8acc46b023e1164090814500420ba4260838722b232248ad815f1a19456e1748d8d0982147c0de883d06c636f48ad879b1bb5456e1758da705d236341978836a2b3116423582e9070e45640df883d22ba456c8afc18b1909456e22c846b05d20e1c0df883d22ba31dc1b0915b18fd45760df82e906ce0d946c0818b1b12456e2eb85c9109d456626082e922b2070441e836702be340a8acc15f18d120a608f81211052209c0105157837e31a230fc487057e187a356c4050d5a43528aac24b02b9454e046812a8acb166483c45598ab2159426b515185de0bac2115149874a11cc046812b205245228a7c4f709ea0fca2a1c54308d945360a381450405452e0d68208a29311cc88d461d8ac6155c26b460d8c1a187426b427d8916123c5b441cf88c6117421241c9839e09f40e45147891e12444de5145a01239e41989016a1d3175487451439f3e3e941a38e36a27f0aac107913ea2830b64105c631093e1a02103c20b0526081a89fc19f039544f62b4837ea277166c89cc2d90d0507f6052858d03f940f62c6903d0cf544de2fd823ea26b053411d513380d205aa88bd1170fb144c6389823ca25f13e40af512d856e416c2fd86e70fba44720d9c1b304751bfe39086ff038d44ae3098250a253448c0fe512780da05aa892c4f902b9448e378870aa24305940fb504fa09e08f288fc19f0422072a88ec54f08fe19a288dc35506dd44663098670a22f1dd41f351158ace156c26b5113861e1082048c095012144460d482d9041102460488020a21f13dc881510d86aa0da2885c0e707ed442638e86eca20f147c0b651058b360b6410290ff80d2082287dc1771eed1de63738778a1e3126c0528138a1df075427c8160a1d70f2421150df82ca09aa85dc483217543461aa839aa18f039c12950c58ad6417a861c56d0132076a85fd07507351b4e11281650da61c240fc472b8cb6189c112872a8fcf14841904765814a126c32d858d07361d843b286b90e4e1bcc3f38139081a19ea85dc225056a17ec06d823f0e2e1c4c35d87d9025a19a4042854703b5427e24d80f1062241dc09c509d8532075a20fc41f21391ca639487e88e571cac33d509d89320c443138431078610420e6c2310399416e1588479011a40b606d812ca057144c29950298eba1b8a813c4fd02b93f6e1fb83f30f9301143e44f9d89e605727b5c15d02b612ec00481709e1f01bc19142fd87ba00cc82d82fc9ddf13cc743c03902bd01ae0358f208f37175c299431f87c21e6a026c04d1dde1e4c18f8f9c8f2701a43c9431f863e3c3c7434f318e421bfc0e54ebd804e0d1c75e441b89fe106a026cfdb009a3e7418f817d1d0d013618f8e871fb60134798902903123daa810c043204d40762788532a02700240b04f6b9eba3daa7ffc03d01d13c26036908a9dcb010c27e824d02c11df63be84109d9b13fc023830c809b16ac7668fdb1dde427481485d72042013486d46d5807e0312026d09f1ffe3d2c784902b063e3a1c026800900e2407419b838f03123dac279902702c201dc772822f04961b0436180c9205a1b543b580dd076e0f4c1f0835d061a404a84fc31f03263a1a84ec31f032e3a1a20dc0472205106620d841908d9420e1ae84ac82df13fc0b7506189e205be020816ea05f0dbc3ae8756a0570c7c74380230052009c7b58ee5204f13cc7b4c24902c13d9e03786f89ea70d642a24f378a2e14ca779c06b0df13bbe7778f312052002418f8e871fb605f486d8f9c9ddf0c7c7438eef1e6e3bcc7b584f302c2057c18f8e871fb63b4c0be8f9d1e7b14640b64ef3863e3bcc7434f31863e3cc47434f37a0523cc60cb8fda9dd700947754f198a1a014c012838d1e231d1c18d4eeb809a3baa777c31f1d0e3bbc7b58ef383123f6a777c31f1d0e3bcc7ff8eef1f3a3c3e0be8fda9de70c7c74381931fb53bbe8158fdb1dde03048104eef863e3a1c0cb902909e6436c0b0804b00e201a4124901d1d9a3b9419b80271dd71d1c352431f863e3bac08d8ffe9dd73f6c775817b1f393bae7ed8eed032a40a23b6c3e70eea1db276bc4fd02c13b0622884249d5312ec83c431f9fb60c7c7548ec120513b4e15e90469d8305fc8658f9c9d530e2418f465381ea034218fc0bd1dae3b047b580391d520c7c0b082bd1da50c7e813901d063e40a419c85071d823dac27f84fd202640b4329803121521cec851877f020a3c22769ced7208e0c7c8148fdb1d7e05fc7ce4ebf80c605aa18fced7203a3b047b58039204e3f6c2798161057a3bb47ce851100ba3afc19683332026408425680b9017e0ef47668ea9208e14cc0f4807d0a2640ac1ca80a915721b44219874b063d3afe7698ebf1d823dac01c84f302c23b5c80e8143017a3baa776c06321b5) (ReplayFast.packedGroup 6 0x322429c83871b1a1554628803922ae1bdc6d38723196e02e46de8363065628ba391c0c31b4e36f4195838f14611bde790807f0fe2155462880391a1a0a7c14a8173031634b46ed851902e21e2c1044675818636f22aac07f0aaa179e0cb8dda8aab05f486d8d2c8a73011c01d88291a1901fe3f8807b00fd0e4e5078115049d01fe1c9828d053e076c3f8807f0bce20fc0e085390aaa0d9c6f58c3d008a19d40c58c4c8ceb0d7422c846720fe19d41fb45558bce01fc3f8828d053e076c41f83930a723c846208c490382008c2aa8deb187a011461388dd0dee1b2c8ad86f580fa023a2aac46b08b20bc41968387145d14e662481c1051a0a7c0ed846b08b20e146228365094e290a1e2c27b049d0e4e146829f03b61fc403f85e7107e0704011846b08b2045c1c98385188a172c1b280c5078a37ac61e84e7008a309c517806b11ba310437b83350f6231342aa907f07de199c62c43c583820d94517806b065631021c9c5e7051a0a7c0ed87f100fe045c60d842d107e0704011846b08b20e8437a82f105c213941b38387107225fc05d8a431846124423b84a900fa1e5404786c70d963c8439f8c4105fe319435083c50eaa14e41c987228deb0a3414f81db0fe201fc2f38117107e008c6f58c3d0276011461388dd1e4231041718c650176308c03e86f498cb01648ad4c1d830e062c61c864b1899237627381c102aa061c0c58239187231343238c588deb309c37a86a10192040c615483f88d6116460f803b007200dc1c3915718d2062c64288dd183a20fc3228c6518ee11642338c8307ea0f7451f4c1d98ca31dc22c84670bae1be463d864519060fd42e4832d07ba2e4a46ecc6518d231dc14684590536119c648825707f6459a2f3c5e700fe065c642851302fa422c635483b824202bc100817d18d5179e03f87f10bce20ec46e8197196645a41008a6d82fa34a246ec19711ba36240238a418312342a46ec3310d9920ee79081971b451ece3d98d99069a36723d9c337067636ca33ac35d20fe0a3423082950bae18ec33a86810b9229b4514868b14dd1c3632283f48bcf179c03a916303821fc4146829f03b611ac08f845908ce048482b804309e60e1c0c9870d22aa0fec0be8d1b198234d41b3878987c228fa386c17d1a31179e2f3807e8d9b0d9c46e45e78a26422a1ecc60904a5088614d84671eae459203fc7f1001e0044146829f03b611ac230829508b20a6c2338789107608141108189032e064c2f3807f1a1e377c1ec8d768bcf0a6c2338c69190a31cc1ecc4f30a323d5c8b7407f88b211ac3f8846108ce1e2414f8295107608141108189032e064c1ec83870b660824011800f00220a340ed81c10bce290403f83671de635ea03fc51900fe432c6bd407f838225fc2d984e50f0e1ecc3da86cd20fa1c3417f807f20f23072520cd8906ce291405d85de8bcf179c6c484e50f0e0d9c19887ad8f6641f417d45e78a1a0b8c0e085370a3229046808d6509e613943c3836709ae1eb441c85e70d45290628c829b08ce3d2c7ab8a4109e645be26b9165a2aa17ca520c461061e119c2158d0319ba34441b3840f14810f6600780110536119c0238d0b07b23402110c29f052a20ec102845908c211ac23387890fe2003c008829b22de08841788deb0316061c6268c3907b314642788f5709ae191c2f94221a2de307c0e08c1b051a0a7c0ed87f1052a20ec10491650b66008c2358459070e30f4272878706ce1ecc3da897f0d9a41f438682ff00ff11f404e81e1011e088451e807f05920ab424d81370dd61b7c39383d9025145be14f8295107645b605b8208a2cf0f8411c8a10a2cb02dc62a4deb9bd6011c01d8c2e9bd730f401c8d02907720ec6f59165185e458c0cb81710a32342a8b2cdeb1076458c0c4818b02e21464626515b8176308a6f5c07b0fe1291e057908090771fc401c883b18aa05f40cb8d311bbe27f628c8170907711642358121023e415c1c387f100720a3414f81db1076307c0be8c6b02e214640cb8c84907704840e0883b06ce27f452380af22d5291e4fe8461052a05c42918685148e163451e483b987a05f468d81710a32065c6c447f1851a0a7c0ed91590fe11fce05d82088fe31fc4146829f03b6047c14a812122ce456c8ab883b0fe60824102814500420ba48b282e9191234346c683631b7a02e4414c18918a11fce8ab811f024220a43f98deb03d634b40a28021099205c23f9c829024202bc08f812122d6051401082e90fe5455e8b691571911456e8b387f1051a0a7c0ed846b023e0a5422c8121070e0ba40108145040a45a48b5882922da456c644516d837a0704686516ba2d607b40f48d30a2d711ac230845908ce32740f59080a2d3048405751678fe20a3414f81db08d6047c14a8459024235546378d5919fa45a40e1838705d200840a282051a2620a40fa80af19411fc6146829f03b611ac08f845902421fc46aa8c6f22ce33f48b48385070e0ba401081451a26132c26181790f3635428b4ccfd0386047c090883b06ce3504174802109860c228b3c28d053e076c8ac515b98d6318463481e9037e20a28acc11f024245623f8d15b051a0a7c0ed811f02421fc40df81c122b231a28aec32b11b545660af8143098200823f8c28d053e076c8ac915b22ba116423583870fe220ec8b2c0bb107d20ee08f81211076))) (q (q (ReplayFast.packedGroup 6 0x45548108c59184e0fec1f08a0104362b0a6cec5d921b630c40f588dd987216f416e8a908eff0a3422c8c2f030e30e43238670844301fc29f85d50efe23741104d859b3a0cec1988d849b3b35ec1a38d9c805300a40128c6891bb13b42bb8513051a118414a84590b4219c431d8680844301fc3bf84e1005e0884626460d8c1a19c2110c53f02fa06240c98d291a1635c40a2851f09f24564110801109ad1dfe270802f0efe23746f5851f14d937ae0be908b1a5136ce2ea90e49a9b144c2d048dd8a2601fc2ea828d053e075427c85328eff138403f85d5051a0a7c0ea84f920563132282c505066240ac6d14505a0563622270c07f053e047c146812109c21dfc28288dd20ae075439c48dd9e4235041a4833d11b93506620832f187914163bf84e11a82311419a850518813506270877f069e0cf42828d988eff00bc0cb877f0fc200ba3bfc4e1005e0a7c08f82950242415c3bf8c3d065e310469a820902fe418c6184d35853e0a5409080af20e20962270c02f032e138246ecf211af51ce627b8738907f0fbc182450580d60312270c4e1005e0a7c23082951892237462a8d3505d6141405d8c2304121a0c0f68aa50cf23d0462e45058a0a237429485e28a0b237462a802f0b7220fc61e84e11892307c6a085051889350605d8c55053e0a54611820903da2a8269ac02f11ba315441f8c1f18822e3c61180bb1882315461e8c1f08d61164622838106c60e345bb4b8f80fa0e54744497f80b2440246ec07f0a7e307c41f8c3d09c231240178505188a1754230829502fe30c428f8f570d021682282c5cd09be1eec82e87a70a5a1404282850718ba310420e8328907f00bc08f8121107d1386017811f024213843bf8c3d107f415c3f0c18b185d1dfe0cb802e8e730de487444e1805e065c26f8c1f0062062c0bf8c2f1862138439c90a9184e3b9462c44e19eae3174282842d08c2119c39d905d21461e9c29685b918aa147c7848c2b084a1dfc1948c40846714fc859402f805e35442708d3b171e00bc6a884e11a7608cc0a188dc846700bc6a884e11a7625fc08f812100420ba46a0802f1aa220fc03f87e118de11ac22c80c31a920e04119497f807223760c78cfc8fc30d146a68db289c31f840178d5100fe20fc2708db30202338408f812111ba00841758d45080e23ba3f0c02f1aa220fc2708101085a047c230812122a225fa270c83f085a00bc6a8846108ce34d46898f571ac237ac670842509c20ce48328d4489c31024270811518691386270811f0242064467e9057008635046628ebd20b21f826f5c42d023e118423380f9219610826d9c345069635045078d489a9b00ec6a04d3582f2061467e8039186933060c88cfc907f00bc6a88d4d107e330461a803919fa063c08d8d3a9983066408c8d3a99231d1c3bb44e189be13846a0804719f9320e0ab81d498cb014c0288d452196344a41fc83f005e35440618c350dee06148458d1291bb23746a84b8f833230d2507c4f706f20c2241fc02f1aa2047c090883f12ff008446ec143028a33f40bc8d12907f35240178d5118de11ac22c82e91a820e041a0823386c6236a017cc6f08d6047c22c8121046600bc01082e905d635046a2883f1a920e041b1915c907f08cc37b87a1907201fa3c5c5d90a651d166a682eb1a8a0ba46a0846108b2119c32386411aba0fcc6b0842107b61014495402f805e35340a18cfd028a344c325878a87271844338402f872608cc37b807f09da00bc19985330bb23522017c42d0e8a30d4637814319fa00bc0a28d13046601fc27687a10e7605d469d883f1a8242a43238d5c907f116423386472206043c1fb47a1828a344c02e8511023e428c3bf831d19c20ffc07c478b82ea34ea3a2c14319fa05140bb8d128def047c09090f6846701fc63782331a821bdc61a87451a9a0d1c3d0878a90731764414c4ed0a651e862ec84ed0a660a7c14a85130a32145c6ac8d13040a35140289169194201f40fa87a08f1708cc6a086f7186a1d146a6834718de352485083631a9235342538b7c8e8b1bdc61a82331a8201fc3a28d49068631bc1b190a108c20a54062878b1e9e18fc6ac86831ac21fc633c8b828f170a7c14a81210a2614643c4c205015d1d1627685d90c9614cc69d85190302344a37bc07f04661bdc08b8d4c8e4713142be46f79a8200dc6628c6f08b2119c21683dd07ea1bdc6a490a106c60cfc5bc46f7885a13b423084670bb214cc28b85151a8a3584210832d080a2e3a119c047007633f41198c348a730a3422c85d906f21914338857a864b18441fb423382ee0c9203fc7f100fe08cc6a0803b186a011c67e819102ee3544192d0db1a2508ce03f8c6f1aaa1fc4235845908ce0bc42728367070e08cc0e18cfd0072010c61a8cc5064a35341fa834707ba2de2192c039186a008c192834906620e4c6a8432585f61d14362807700a601440278d451a260c94670423388b211ac178838700fe31bc6aa83670fe20a3414f81db046600e40218c350a721bdc69d81991aa228bc1a386451a991bde29c855589fa455229cccc505e211642338d5d07f61e22119c45908d60bc41c3807f18de35541b387f1051a0a7c0ed82330092042c61a8cfd031a34ea1c9c6f91a8908ce67e8037198a0e4c11981151a750e4e146829b072501fe3f8828d053e076c235845900fe) (ReplayFast.packedGroup 6 0x378c6688257047220aa110c1df04410ede0de8d0284430a3414f815703aa01fc235845905d20e04024802f052a080c11083b722d61b648b04157809200a4017807f08d60a7c08f829508b204840a1905700720e0437b802102ae077c1018221076e45ac87285ab0ba613846948c9d1a360cd41c780591d2513860f4817f19650ede42e886106c60e3c653422198d63184100c38f03d221820efc0b70051055e1758029005e31ec6bd8363016e0bac68f829f052a080c65581e910b9035e0a18039004101266918029005e047c22c8467024201240bf817302f636e40308d6d0286415c01c9021212e00846c08ccb1b8a0fec1f0886503d2014605b8cae80930a7c14a80b7040500a614f8295024201240ab87890092014462282211b3200a401784e101ae014c08f81210312018482b8f4b1eae36046758dc9066232420abc04900a2311403f802f09c2088406b85d302fa06246918f5d00c101460ef802900a200bc27080490442035c03f83b70ba208041b18c7b02ae0c92100cd7b071a0e3c6c88ca70a7e174c28985a3040205f468d45d180a2077c01483b7005e01241ae84e10442035c03f846b053e047c146846108b2119c090905703aa1b643a3838d0312343a192c6bf18f500a608f81210052415c19243b783be08841db8c7b066e00bc02485d10a1a323441d80c48ba3014c78843b7805e1384024822101ae01441b183b70ba2077c6bd833700fe2e242e986c28ba3174401743b783be00bc0288221053e047c146812120ae0754090811f20ae11ac230845908ce1d1c19b808d1461077e028835d005e1384024822101ae01fc14f811f051a118414a8121183e31041b18c3d20ae075461786d9037a31541c680c50d0602bc52982050cf23d5c62e405180fe00bc27080490442035c235811f08b204840288c1f0f4230bc82b8381187a1d9c0ef4003865600c41db8e930ed2000c364808e8ecf144c2e9853f028631042d18767071e308c1008c310ba2242453688d982f630e23b3c5d30ba22ec20efcc41065600c40908c550b7e0e342868b8f0956308c3b48767015e41743db81e103be0bea3d0c02f00a2307c1108c4109c2012406b807f053e0a342308467029606f40ea818722c630e40a285191e963d5c615842b18ba103c4228a6d14960e3462a47898f120312028c02f044211ac08f846108b2119c0908051066e0d0c6bd90570e8f06246824051805e012403f84e10442035c08f812100a231ec029817d031231ac63490571eba0c9463b85ab0ba63a2c35fc38d1919055e1c7883b18c101460178189004a00bc02484e10442035c235846108b2119c0288d0500a61d1c46c4051805e0124270822101ae01440be90db1a3d014601280530e8e0124028802f09c2088406b807f0326014c090811f20ae00940ab86bf21b61e84847831b01e6346a3d0c461052a0e341c787a10a7e144c32086810ba616823d0c46b053e118414a845908ce04841028a468d873c646c846bf80a643b20abc0530242047c82b80251aca05f468c8157211112ae2df838d076d055e82e86c905f61bd42558ca506361e4c1c68d7680a30094017804900fe138411080d709da11ac08f8459024206c40de80510d821afc361905d21461dac3d088d920ae0e0436c8121023e415c8ac804302ae16fc1db838d1ad235ec6639155063e36b20abcd9102ae35dc18f91551be12366235846108b2119c682805322c63d2c7ab8cdd0eee34423d0c193005d0146017804909c2088406b82f900a601440278d1f1e96339a39ec1931ad10be6012807682af343c6bb902119b1035e235811f08b204846428c4d1b72368c012833705c6014c3d08157037a342c0a190570702362446c88db010e00840218cd12112417435380d705f1055e6428c4d1b72368c3d08053066e0094235811f08b204840c48d0b0286415c1c08d89145e236c010804302ae334457780db00ee1cf417c47a1823e04841b187a11b1108868658220997718142f94a6d89da0a6c233853f09ae191c32085f28fe71814338477f837a28ba110c6f909c21dfa024c7f309c20124626802f04420a7c14a8d35041205f48318d288fe7138402487f31b4523760c98d708fe713840248c4d0442377c642802f0fe636241988b8f017632ca3f9c02f023e04843d0d05714811dfe6268a6d005d0126110802f00fe0a7c14684ed0bb201240ea877f0a663154090811f20ae0a7c14a85190a2e145437b8c31040a010c0f587a10c9623723d0cc2718ba310461e846108b2119c624842107ea0f742028abe8eff1dfc01780bb04421e8428c851702fa31ac6988d1f171e32723bfc121023e0a3414f804903aa415c03f85d909da1dfc79b8d848eff00bc146829f0092075403f85d90242047c82b84ed0c9614cc28b81931ad20cc46b24325804a00ac63b404984420a7c14a87f322d2088403f83250efe176401786f9009232ec4fd821b152132ee10c8a070d322812024c11f024245ac0a28f5d1976083c10b884f009228da65dd16b028a34041088a2112fa16140528cba9a03047c09088cb167201260108d85021a01222bdc1890326340229cc5bd15410c962ec84ed08b2119c1bc87c9060a15ec29c83248eff00bc110807f09da17643bf8577098a14ca3bfcc3d18aa1764276829f052a1164233877f21b630c410281eb1b3a)) (q (ReplayFast.packedGroup 6 0x1fc6448121007e047c1ef8d55028600841758da701ae34b414f8295196e080c10043df8a22369c1ef80d71a5a11ac65b8d55053e0a5404e838f03d2080c54c451180ca314406b84b18a2234b21efc07f191200fc1ef84b118a20d3c1a1834d1bb636346e8878321a613cc146829b0c96094c0b044b187be01fc644803f00ca369c19a832b1bb63634773809909490f7e03f8c89007e050c08f812120ae174401040d7823e04841ef84b118a2018c06b90570ba30bac6c6832b1b4d12c61ef811f02420cdc1a18da71b1a01c482b43df80fe322401f84b100d2018c038806d196e31446d3838f1aaa174427981610c1a33d46d3846108b2119c810824b0c9633546f783f71ba2108c20383df17a918360c98d748bcf00ac810824b19aa37bc876831e8ba3179c62844b180fe322401f8143023e048401082eb1b4e11ac0288cb688d701fc0598c8880ff021403f8cb7096211ac628851182fa3552258cd2d00d200a2235c07f196e021425840d7823e048406b407f810a1744628846b071e369c032807e88d71834696809d074211ac22c8085070a0a7c146829503b6355410181e90a222a9a306c5d118a20214031807e8ba302741d0808500ea0312288c08d13fd138624e81368963017c03f43b78a5a414c3dd437b9ab205f469843279aa20cf46a24325866a1f3a110c2211a26065c694422182fa06146a84123954a2cf410981651a2503ce0c98d1880e7048c0148073184601a40338c31186a05ec61c864101e505a600980150a2629b2097c4ed0a263d12091c02900e6308c0348c3102d230d2079cc2b1862099c62e4073986a00a40398c4100e230c40b48c35005201cc620807100de0a5404e829f040630c40f48221027a30ac60f807d00960024146812309da03cc0ea812f02c1088646c8c30825f08bc22c84670c9640841258c49184e0fdc62c83df019200b443181258f1e0372091cc35005201cc6208071053e002414681db01e73b9c8b1407380e630d407981ed18aa078488340f3824a03cc6248c1f025e30f40188122825f30d40148009053e0a3450781db0e9a30746174123986a307c091829f013a0a541048125025e0c3c1df8c3d0baa175c6288c4d1a821b32097cc3d005230d460f830f01e63124039806d18560494025822105c601f4004846b08b20d741de8387064e0c9437a86c70d4212c409d82fb025e30ba192c1b106490c9e39d873f0d421b2c09d808f185e06c4897422181920434613412f9eba35046264125813a0312091c09d018a0e84014807300da30ac0798c4905c6307c03e8c1b0096043461380c9005a048c35386cf01520e548838c54824704fc0a088670fea048c0928491095204bc390879480e703cc624830f013a00a4081807283bf1e54254416982fe3132079c09d018a00a41108c3100da30ac203842d08c2119c1878423183e30d414f828d01e607840f68c5502d2076c62881c11306029452541698a3e36ca079c029044230c40368c2b085a1184233830f0846027414f829503be08240798407183e30d414f828d03b631440e08a25043e29842eb8c4d067228ca079c29f013a0a54104802900da307c61a800901e605a4192c1bd225e30ba0b4c739187a0cb46158407085a1184233830f084628ca079c29f013a0a5410485d50a7e00a40b4806d1856101c60f804b0026002400a828d08b206c40ea84f902c203cc306857481e70d741bc8c3d00620cb437a86c70d96428c39f80f30639077e014806d1856101c216846108ce0c3c21181df18aa0e5455b41df885a1184233830f005201b42118c2b080e2adc6158407085a1184233830f0846077c54e4221885a027461a802900120a7c146829508b2119c0b181e90406458c0bf817b189a30e477384f32042076c0b08c27049631641fb83df018a1764561821f1515077e216830f183e30d414f828d08c2119c19c8311189a175c28985a521ca076c62881c1140601263188420805f0b744504029805e030c014402f809200bc0b8c51f211501461c788e2805f13840148049028a00bc08f812102e236e402882eb004200e40c5806080a313840b88db91b8200a402481450442360463f802f1b320cbc5c7805082e300a4024829f052a077c01c86f702e1077e0178029009213840ef814504420a7c14681d520da11ac22c8381064a28f419383630a210c9e6c4818b1a050c96192832706c628bc19583411b450c9e6bd838d1b21077e0d8832703be0eda193c03922b1077e0a2822106f6077c1a08c85037a342a0efc145064e41b40ef432784420dec1938511a2be31a2193c1bd06c6342c6878327095513860148049053e0a5428c8171a2da05c21dbcc7f037a01821bdc3b718ed000e1b1800283bf11ac230845908ce31ec0de8d0482af14fc8714049805e01240ab916108d6118422c84670df2077a110c11f02420ba401d802083bf347c0b98d048093055c017804918d605cc6344049852a0a7c0ef820308d60884146815703aa0124014802f00fe116427086bf070217441b1877f19f20dec64c8511071e01f40f491008d7f0a5414f820309c2047c090803b004220d446f81bd071e3262270c11f02420cac2e8803b0dee008426884e121c245ac413885f037a1e8a2e8cd03194e346c0de838f03d227fa270c28d05360cd4199910f1a1637341f783f1037a) (ReplayFast.packedGroup 6 0x395a60dc44114d92f56069811c954f441c837867e953b0824101851f215d1dde16c877694db41bc3e0816b00da109a523c2bf13fd29062b58326947b186407382549467146c31c47778b3e16743bb4a318ada0762517c7450a4608124ffc5690ce525fe0b28ad292a306a416c859b02661d14291904c91bf043412a415982b2185c12a48dd81e2125c16f903902690a0e14181f104d5236608f82290f3d219e0b288659d8e44cc7b64861a27e217e38186e2907f17a42e8483b8a7e075a41ac72f206e0dcc5f3482b82ca09dc7b6473d85320a2c14f873c8feb037c01047e188f619a23e7c22b0be517462e880328f670944129804302bd1e3e4a8895509ad1da63b4878f09ad1e8e2a58a428f4308ac30490928f1f1a544a847898c6242423bfc22900411dde15e879f209208ac26b47698d2a25523b3c37305a644a23a6d037026d1d1e2cd85e28e8b081403482088e7b412464d82a48e7300fc773406980d2422a12bc0f1026107760ee82568e4b0a9482481ab09ad1bde0ac81d88da340e416f45f18be2135a121c24305491b262cf84d68d8f06ac7a946c5859204da361c1ab0a891b0607886bf892e04d2350c0e707f1077614c81dc8d0b16542cc84d68ceb0b3c84f460d86563a4a059c3510165179e15b91488857122c215408f8a06023a2c8c2e70e490f1e17383c6834f04fc0d3435785ca0d5a2bdc2b708d510262218408864f0afc193429b85760a6a29ac51720390c7e1a390dc806700cc18f450585724472275c4f302c1016e02d8776896b0e542d9850d03da14dc2c844b1808e1d32235c48122a5119e2408e1b22a51186256837d03a9105620a8134824b01f40168124885710bc81f440f86aa11e4227440988a2116c1bdc61922150c9e309866e85f30af484e82508537120c09542218ada076a0fbc6310ca105a62b9867282670b642cd867e8247126c340867d0586160485f813681e718bc87940d7858a083c0cf82df050a096c0fb403d893641dc0994017807a005c7ff40b389be239486e408f89b63d5203fc51900fd01de7588ec302ee37ea039c3790ae9018e16e88ca805302cc014404b89be0bea012c06301e601cc110829b03a600a403880f300e60a6c27c81d3005200240af81b1024605841258249044201a4036804b053e118414a846700ee065c6d18cd1190a33c46598027011e009427582091bbe10ac6f381ed01ad023e03e8da309f20a3422c8395071e377c6dc853f0baa19c42ba835d06f2023c28286c9211101de079807304420a6c0e9802900d213e4004815f0362048c0b0824b0492012c1468459064e35146508169198a31bc03e8395071e009c6ac8d4900ee14fc2ea86c10d9219c4755808e85370a6c6608d508537065c520407381e612c40398c35189a074c3f040258a7e03cc14d84670442147c0918f0902d2065c0c48da3196633c468582e300a613e40e98029190a0054004802500fa42cc0b0815f0492092c0d88cd10be6032483781e101521b3c36886c90d4e1d2c37a84b508d60d742568d8882d303cc1938d451aa231940c8850719fa0c6c0e9875118de1b1417c4123824606640cb8d3a824723746a840f389da10240a181d300520054091851501e614fc2e990f481e710240e984b100e605a40798d59032635da079c4b10812074c0398169005203cc038857b024614d4034840f072a0dea2bdc73d1a8914d67ae85d90c7e1eca207cca5032632821bdc50d096210240e9807302d20dec012802900963c421bdcc6f032631ca0b4c641024710240e98029096201cc0918d61032605f46bc8d3902d214642bd412388c20a5420785130d0a102427681d3005200240b084b100e61464079824b2042144c1bd829f052a081428b845908ce192c1fb910f1b0a19e4091440f8812074c01480091dce13b40b0801502860a6c23385350496103a2bdc29f052a01a4104816c8a6b13b420481d3005200240b08015096201cc0a1829f052a0a6c23380f300d205b4104853f09ae18242f940f38a6a03cc689453582fa060469d440f8be6135c2ad882883a700fc0e944098962179c28c840f186a30bc7a584b1030e30e46158461052a119c3258641084a312462e8681081220a42ec85d3188a315425386791815103e25885e70a321184233840f19fa15ec7a58cdd0c9619042128d091a2210244148d090bb201841a684a71731103e0c681891a76183420784eb853e0a5483790ff1ead103e14a84610c1a1a0c6ac8f4b19c204ec28c814509da0a6c2338d610632191c28586791a8a10ac6ae85f305c6103c2f484eb0a69183628c814514da192c3a245358f8e253c29a84d68bcf458c6898cfd02ee30d22e8c6b11eb5074e27c81d302bd12c605e807900510f7e1f08ab484030e544bf40d7881e2ada03fc3bd0a65018e03f8dbd0ba2035c0318dda81af065c6aa406380c6363406b800900fe36f4830829f051a35540ed81891dce3432031c0d7009600241008d5507be018c62881970312064c6ed8d0d1aea13cc2f3816087bf3554696860d07bd08063068c510662369c06b801500120804258460d80fe19d22e8c0c318a1144627d883e88d70cc418d40d780fe36f4060802880ff035c03f80bd1911035e62880d71a1a06246aa4201823e04840a280710041035e03f8c8901ae34b46aa820101620f7e0be8c508403)))) (q (q (q (ReplayFast.packedGroup 6 0xb3c12b43d1845a0f4214fc29f004a151c14681da81af1c2c06b46d3859a1b4a395c2d10e551d9616b876488cf0adc2334ec5831605cc7c94e319c5e38c2761ce5d068239ea0f4c1e91d8a3b2c0f58ec883d307a47618f74a1130adc095502d856e40b283ed071173a10bc5ca5071886610d45fb506da0ca23bc21788e8947b09ec51e5065886610d4495422981be08a2831ce3d02ee3dca624cc491efe05f47254c498326312282cce391ede06047cf49eb891e124424589ea87df0fbc12945258a4a135a82bcb5f085e2d9a82ac9e9085e2782829cf5908413fb6725832f1c993ede7db83311f813f8e7f183311fd901060208306a0973e647eace5d1faa39ea720ce411c720cbc71d4f419e820fea821c4bb0651410615b8128a07f2cf421a8b60a07b05cc0c48e2ca03b050c80e41dd98a207746a98c371857061468b4c279856309a81dc2990e8940b615d8a2a989b0d248034c2b9856064c0cb8d72833331340cc502b855a04aa7cccf9920160cc480c501d828e075a7ffcf991cba3f561978e6a9f330cf41a490029eb711cc2388aa89eab3e9471f818d1e453d3e27c857c879f106c1c14229879e08a27a5c4ad060a423427d825489df38f40c08f7284a313bc27982508083011c0204f45856e08642334e319e463dd40bb8e3e989b3134718817f032a389a718cc4d1c6205ec7294e2f9e8a38bc0b98e1c9e8b06240be8f129e8312b412a4097812e0082329c4f91d0d08a611486528e4712ec3914f3785224252392c2bd0e493c663608b66900f1b7c2bd4803a02a407c19e8e768feb200c1d7880689ef084c628424789ee0c1201bc0370fe9090e374813483bb091c1214041857a010402281dc83333c647b68f770332389278ccf191c82060c71b4f19830a06047d34f1182320fd2779c6c115193b1e23a847316911dfe824877f054907a60f681e91f313b0e0fa8fd49d7b3f4c74e81c31e453ade162826a9d630b3486f4eaf9a063aae85886c082630b4c0984cd98c0e336242fc48710bd0726046854d039215ea749c2cb059227c2235c08d0a9a11aa0d9c0db0366340a0fcc20d033e07e22bfc4b1224a15fc1c141ef81b633c46814131a06e1c64390813103de09a2745c225196d3a260a68ae689eb13b427a864e9bf713b48284df186120fe26f7c69514d137ae34a89ee9bcf09cc5924de38d2a23126efc11518a117c682085f108d9376e2b88dd18c1e19ba675c2cf04ea08946754dcd844a37261678cea9b8b17043338fd89b830acc23e902c9b7b121c1f94db98c32431a6d9c40f16a132861688ca09b5b17d466e4da7829a299a6d1c22519b93676154823e9b33099c09a4d898c5a36226c8ce3f1c820ce471d4d8d8c5a18cc88a4d898c6615620f1c1e304d1360629090a69af71bac65bc19f05621aaa380c2b50cd108c626390ce838f1c043558231038d1e8e3d18bcb14d2153460947a3996e15243d14cb7996e299a6bcc6c1180d1fce16087f29aef09cc3684d7585820a926b8c69515a535b60ea853f1ad313e42ba4cdd856633746814d458c6235126b2c27305bd35861598d0320aa342a6aec56b19aa19ba11ec2250479356634589ee87a30f442f94ca1892a32826aac5470bea19a2673c22504e6339a6a8c6df1a0505a616081689a9341146814cab995625621c9c4870725337606d8cdc84b7096c0fc4d45887a43226a0c5690cd934ee3478bcc9a7344c437e4d358dbe049a2b7c4890ade34c6307866c8ce7122433986710aba15bc7574d2d8a2e135a694cd0314ad34663088d1890bf1844336446ba23e217c2354d2388860fca68fc3731499346e0b1809d04053466221865683671b7437087210e2606ca689c1a9208e34460eb803f807e13aa13fc607212907fe01c816083f707fc13f81fa9a1f13cc0ec4d0d8c461952685c0db226d342630a86070d9101a628c80689a0b185432b4d03856611f406d81288d830b3c3604d018e4206740ed4cf98a2a18e267ac0471d6d33c63708713047533ae078849704da442409a4ce785be410c11e4ce184ea09dc5734cdda0aa08fa66cc61509ad30c624182bb18620a6a66ac1db03ae334601f8ed68c070bbc17483f28bff42c42bd44af8c0612bc2ff46c98b3a1b22665c51f0b41331e63f866e998b127416b813489c30b5c270495592c625542c1891a9983316c3338c52996f153c5e44cb3858a0b7a62cc52f18b132be036820699572304345895e994f44241344ca5a096057a2bbc4f90aed3286313867a993b326c0368202993708240b8820299330afc88c47c5890a1f12648c24f09fa094a646ca690d1629aa634c19f18d1322623f85490cd13216378828498ff094427c87b298f7126481e444b87c6112c1b44c7790be072a639c4f920a131be21e903a98d712141bf4c698b0a1d9a0e2c85f0389063e0c78f7698631b9c6184c658b2e19fa630c45107e93176232845707e90726371870303913166291864e98ab0f0c20ac497082931466288f2521f63902628cc51030a064478547a98f621ea2628ce1302f23892186c30d1d9a01040ea4c4d8326065c0be8f84989305ec714473785761cda622c3cd0c5a18243e74c3d834e1aa261cc441084d30d61978e6898631f743344c2f9c8e199c7214c2b984e30ec0ca8c4e984f30dc69f81991aa5308e14c81da983f034c0ac4c1d8cce) (ReplayFast.packedGroup 6 0x18fc75080171fee0d1c0aa832d0a2a06347998fee831b199c1c48ff082ab307421d40b59c322bd400b8a3709e213b427986410c7618fc0c686b1043608545158a9305f207640d48d1301320a1c5a483b1016a02fc2e48ff4816b13640aa80b52196080a0c6ce1915ea28dc27684f30c8218ec0c6821b0469063670c8af509da13cc320863b031a08d651582f91735063627984f1002e18fc31d864109da28dc57a8e19046a063417f85c7173709d457542ff89e213cc31d8e1317360bfa0c6c18d068e3c722e3c6410c7613cc72542359e463d547e98fd70b8e08d47e58aeb05f202fc51581c31d39386600b8a3709e2190431f821f04ee1ac68a18f9f1f4a0cb41c48fa089b338647ef83471c9d05560aa84d91fc20cc472844d99e7e38aa0aacfeb1fba0d1c7264035806a055217fc017146e13c427684d90c8218ec31f82ff1fa63ee47d4832d02ea3f0c8658f7885ff053c0a6854d03861ac472b85c71f9e0bfc7d946b1a286063471c8e4705ff0bfc35884ae9caf395c05f8e9a9caf0bfc3a087c3095e02fc74f4b9b9c720f6c7234af5802e28dc27884ed0a6213cc320863b0c7e0c9c42f8ddb0ade2bd410f8e571d221a6474b827917353a5e58082f30a9a3ee2748ce910d322c52748c279029a3ce42a686991771395e72b869914ad395e72b86991485395e72b82790d32285272bc2f307620efc7ef4af595ea28345118a27143e10d417990111fc208d47a14af584362bd45718b41029a072257acaf50a9a2b7c5a2814d076a0efc0304af595ea0bcc56f8b45029a10d47b04af5a01a3d1c21a8e88802f28dc27684f315ea395c59d832710be376c2b78add1666287459780db029a02342a68ed9002e3a5a72bc63f0c76190427984ed09e228dc57a8e570d3209e45d1885f1bb62e4451a8b9b829a2e6a72bc69915e60c9c5d14b9b9e763cbc1ed8f3497272eac1938af895eb28dc34a8693166d28de2988b93146e09dc59c4a378c7e18ec32084f30a6213c42768a371efe2bd45c98b9b1b4e392e08482549b4f3d247a3818d1cc12e6e5c9864109e618ec57a82551736369c196834707b604247398e2302ea432c71a4da78c7e145431d864109e614c427684f1146e3dfc57a8b9304ee09546d38e4b0c623ff2725c3210212434c80d4da795ea18ec32084f304aa18fc29884ed09e228dc7bf83310212429a5cdc4f30a622bd45c98277147a2d725c9ce4b0c76190427684f10c7e13cc2988a371efe3a846d38b9317362e82725c63b0c8213c47f28e4a9b4f2bd42798a3c98d7086416f4af58a6231ac57482771b4e14c46358fe515e9369e2988c6b1ff22bd2635c63f0c761904279853109da13c451b8f7f18d62ce434b8ba098d718fc31d864109e614c427684f1146e3dfc6d38ffb18d6395c74882751d423ce419f8347029a3fd472a8a291da302fc0ec4e918c8213cc27684f10c7e18ec2988a370cce3dfa72bced1046a199c7a34c6b84ea438c7508e911fce2d1c1a3848518d6395c05f83869ff718ec32084f104f2392c13c8fe58c7e18ec32084ed09e614c42788a371efe3a8428a86671fca0cb41a38fef1e6639527fcc4f10c8218ec725cfe70c7e18ec32084ed09e614c42788a371efe3a8419683471ff1369e31f863b0c8213cc29884ed09e228dc7bf85151b4e3fec5ae85fb04ea392a7fecb730d122daa725cea1065a0d1c7f88f331c953fee31f863b0c8214c427684f109e628dc7bf8da704f23a8419683471ff2199c7f78e550d16341c31890de9ff318ec32085151fe23ccc72b4da79b4e2d7413c8ff79fce3b463338fe49d43433c7fc4e919ffa3fec7f3833f068e0d9c7fb8e57017e3a826d3c5fb04ea3f9a51bc32710be376c2b78a3716d62d1c5748a2916722d74179814d086a3d0a51bcda715ea2e4c51b8b7f04f2036c0a6808d1da2005c7484da784ee369a595c6911655369e16290f521ee43846d38435162d43de79d8f2f07b629647a28bbaa1eb3f8479a90f5029a29641798a44a1eb2c5c1798b029b4f369c59150e1829a369c21a8a589eff13c429884f30c8218fc5b890f521c243dc6008a3d165209e45d38f7f1c5638548658e2702e6450a7bfcf3f068e432c79781771efd43de87b8ba69c97392c1ed8e56a1c343d431f863b0a6213c45d390e1180243de21a8c129a93352416f50f58c7e19042988b7109e6145413b8f3521ea39440c48fa4a1eb2dc45d3807918261a4460c8631181a0ca47f5831117d943ce71c832d1c7538ae725832d1c9938a6715832d1c513e6e06983f89c33018473b818d1fe5385e70b832d1c313d967b281751f352e6e217868917353d263338e651e9206347f34b9b975218c45cd4f3f868e0cec7ee818d1e7d43a63338e22a1c7118c22a83f2a1c304241fc50df965617ec60150dd832606347934f8d830e30ba742c48507e538ce7f281751f1910ee7428e611c423954349803502ea38cc21d832d219639ba21dc3db0875434e8678f65031a429a7b2c6671ec9433e3338ffa9f37199c7cd50c79ec206347fc50a981320762853ce7d0cce3a023b1c7630951163e285858ea1431cdc8588134a13f15a442f509d85b219fa848c14d00c1423628b8320a05b15747a95013814a42fa7dbc2b302513e4e7db8349067a3ec2765c16d02d612ec809432580b20c92764c2ad2059376e1608dda84af)) (q (ReplayFast.packedGroup 6 0x356c8408d930d9a37b2100c4f3044200fc2ec878b1eba140403e81f59ab605f4699407d883a345c651807d03ea080220ecb8f02fa327a02bc0c300ae176461b84f3007e0a8414b865d0cbe08847ae8c57186608140f58aa515421a1c5514057870e015c62943879dde0bf6150828f0b59015e61f84e500ae316c61f84f30cc6198422b865d08ca050c17e8c5f0a2a18fc26b83f3189633041ed893685fb316c61f84f3007e17a417e8c29008613ac117865f19822e4c110867918ad0bf662d803307c21d043e18cc10bf9015e61f803f1dca19146148c4b0c76317c20282fc807f015c20e843b09e600fc25687ad0c7e2bd43c38a3704421e6c1c38c571876314c616864518b530ee331865d0bb215d2616c67918590e1e20e803f095a1e1c21d80570f5a28dc3cd84f3044218fc57a86630cba0cc46c98679070e365461d85751b1e30b62d78c2c987716ac2ec8c2d1b1d0e1e20e803f095a1e1c02b87ad0c920e1a616c65d0cbe199c2978c18946f28dc19b83311b0528de623832b187d1e6e20e803f095a1e1c02b87ad087613cc32586450286198433184d70cba1e2c1c38c371876330416e88d08f0f107401f84ad00ae10ec27987ad0c7e2bd433186610cba197c0a18c431afe0d0c6cd82211b5619e43c3851909ae19143c589771b5e199c6d44787883a00fc2568057188628dc0be8d46870f0cc46a181931acd0886289879a807f10ec20e8057070e106c3d6863f0c8a192c57a828f053a040c0868253007e08847ae8a370f0e36041338c2c8b8f11a422b838103a60dfa1c3c5c70876010c279815f0132107402b83870b8e10ec81082211eba28dc6748d81186e05ec61d4d81866205f46a14ce9988606046b543878b8e10ec8108ee509b21e0c28a8650844311a422b822109620e042ec83868b8f10ec20e805708ae11942e38cf51daa1eb22e3c28f08ae0a74232861907ee192c129422185420a3c110443b8b8e107402b843b189e369419b86b1824a36ea2e3c057083a42b42e3833d065e33a461f45c780ae10748568c431b360d240928d7e8b5b02fc0ed441d80f200e402b86b10982058417480c3051e0a742d685c7083a19146d28d8b065636ea358c2a108d20a3c14e86b11b42369c6c08e5719e9369e02b846905421ac46d081170b59368605f80b901051ac601c829d08ca050c01086b10186360602b845708ca16b467a837b083516b62d68d811b420cac6db4d81867e0cb46cd45ad9afe360c1998d8680af16b46d3803900ca0bac15084690286015c05f80b9010600843bb82291de11dde150828f02b6058427c81da8d63041c08880d080af015c2d68da71c661ac408b87768d63015c2d68da71c660bac331846905460a3c22f8457053a11940a184ff19ea10a41f88d8101ce395c1fb90970d620d2c7268d269caf42ac20e4e4d830605fc6a58d3f0696392e08d8d4e9c6730740a18d8b09fe0fc46958d5302f604546b945ad80ae30742d68d8b1c3330740a184ff07e214822d6c057032e06142d690cb1a3916b60a184ff07e2345a2a9c5370b5a154a6d3c14300ae30fc27f8d1387e230cc60e8d13189d33a6623812582de12c202bc2eb0cc611a4151845f08ae050c02b8349024a0fc46c08ce900de01946168c3304ce317a674c0570692050c09283f1068a0d046748d2d9866344e0bf8c3699d3050c17583f1054211a414e84650072057c6748107022203440108091010602e4683cd4b02fe3492674cd4f02fe349a20ec1110236094a092c057068a0d24754806f00e201946168c331896099c20e8c5e818f0bac1508469051e050c05f808303b60084114815a80af30742928c4f00ca3aa460e8525189e019401c82eb02860fc40b08d2b006e36ec19f81171b9d00de09e822f05c20a84234829d08ca02e405f8cb5190e020c02b8021006e031c0688cd3024a041c1ee8dce983b050c2798c1c8a4b432c290cd2b02fa354a20ec6610cbe148420e43f18cc61984175852487df106c1f883ee99a3173c2db8d5a98d30cbc01940738cc619742d585cf0b8a311c0398c5282df011c150828f02dd01ae33182a1052e197c28e806b040616a20b7c16f141e076a60ec6630cc20bac6964b9b86ce0bea20ec41d0c711e1e3c38d6a95eb317c6d883311b2d28de6198d21066234723d6c7ad189636841988d868f5b1eb461f833b1afd1eb6196834718851dde3bb8d87068236da3c3cd2104be33a23bbc3450696360a358cdcb1a4a09846b745c78b8e0cd41a08d7e8b8f366c1978d8280bb349402e8d9a89b3198c330814305d213fc26b42f789c60f6c1b082f6887736946c58331189d10de26f84dd1b2904c616482a9044a0b7c098872e880f0ef42b685e08763029463442ff8cbe1dda17cc24b19a108d61fc83c901fa0fcc22890ea831b101c21b415586ce00c43d68786816b3fa41968fde802f005c51b84f109da13cc320863b0c7e02d40aa818d1b4e08d41a3843b1f1a43a211ad0d3218e429a0c6c155016a13b4279863b0a2a18fc0c690af1eca3d840ba8f96831b02d451b84f109da13cc320863b0a2a063411a8f47215e38ca11ac6670b923eea0c6c0b5146e005c31d832d031a199c2e48fc70a2a3cca0c6c017065a02d451b869302aa2bd427684f3031a3d440c38fc2831b14c468386312131055631d864109e613b42788a37016a) (ReplayFast.packedGroup 6 0xa84147865f063e0f7404281db040200e465242018772080218fc66305420a5c32f85a10b4a147c10143178006017c01f85ab063e10ec0e98c87076e0f74631405b8a0e00fc65c83171946147c0cb8c250c523c2465f8c970f9a016a1eec79307760f7468b8197016230ca1eec18502fe02c461b43bb98e205fc63643b789be141c86683dc863f015c2f2805f0b5615dc0188003007e13e41db8d53063e32d43c98d2a863f017c02b85c7007e115c32e865f08ca05f40bd8c4f1ae6425c20e831f1bca0fec66982fb07c21cfc5df8bbd0ed61a241dd457780b20e3c3064317996a328c0bf8c9e8007017c02b85c7007e198c32e8143000615dc2d583171bda074c27c857d191e0d8c2d68de1076f141c26f83b68b5b198446d852f22290c5e001805f007e13941b0831718ae014c01590ed05f50c5e02f83610a8e15dc00180570b8e177c01f82a1051e3bbc5bb838f062e32f22bbc00300ae017c2e3803f00fa37b41b08d5b096b172c5bf43b98b862dfa18bc0b103b5000e02b85c700be0c5c1c68003007e10dc03e8ddd0b6e2e2203ec6630cba35a2001c0570b8e017c18b838d007e198c330865d028616ac1dc84f90afa000c47191148007017c1c681d300ae171c331865d09f215f40d88003007e12d41b18c71032a065c0bf8c75184231b420e90970072148c03e8c9302c23254274c22f107d12d61c680570b8e00fc5bb40038006321a1dcc0570b8e017c2ed8317871a00fc3318661028613cc1dc84f3071a198c32e85190a5e15d421b82a1052e081418b443786c216c45d843179a5e355c2df81eb1575017e02b85c7007e198c330865d0cbe050c6c1805f1b1613cc18b8d8f0aea174c6c9838d11c6135c28a85771b2d0c5e02f8d8b00ae360c331865f062e16ac2d88d4d1b250c5e02b8d8309d2364c1c684e91b26143402b83171b06171c01f8b77086e0d943de8c790e9e0c6c02984b489d30c5c2a3805f1b1613cc33182a10cc20a3c0a1851309ae00440af81db0f2634746a1817d096b02c461f443780be362c279803f0286350c21b85010a2614646c98d1d0a6e439a21bc6630cc20ee647184d6862f017c6c584f300ae360c01f814319520e3c1dc874b062e350a1dcc6630cc2423c3528d1d1b26238c8594317871e198c330865d0cbe1dac3dc83b9096a364c28984d7020f2494344892680bf015c6c1803f0a0e017c65483dd0e9e1eac6a1803f032a065c2e78d67187e425c21b852c80bf13a428380571b0600fc6a18195032e05fc2e78d67187e347402f90971eae10dc6cb852d0f4a428c18b805b080a33940838d868aef19e45c644e980ae360c1c6838f1b2632a43c984699a3a05fc6a143dd80b20e3c3e840018cc2197431086450c7608bc6db8dcb07ba000221dc0570bc90c7e26f84e91bc906360188b9a816702f4645407d86c20d8c66b81d318cd015e03e842d00ae00fc330865d018602cc6c58c4f00a6063427e8ee518ba334c31083dd049604743568d731bd206047ac8d2a831b015c0598d8b0186313c03e803f1bca0f6c18f873b0e82428c83d90a5031a37a46798f590a4102ce06180b3187e065c6a140b380ae01f421680c30cc2197461380b309fa3b94089c24b18ba1882059c05700fa030c2168507184e137c01f866108ae11941f9811309f210740598c5b186e30a41ed817f006623a4619905d04661e9c3e58c568167197432f81971abe0f6c0598b950d0e2e5a089c07d085a119422b83f3018600fc0898c5b032e357a089c1130403314c0cb8d56822719741ed86671729000620280010d5901f6061807d00ae309a03ec07d0402192408986431be9044e100864900fa015c01f843b1bd2365c283843708d214b43d3905d18d2044c66d44698b9a358a21dc643040301f402b8dcf1bb2141c100863d1bae361c6e784df007e10ec667803320ba1e9c29685cd1a9d10ee6e7803f0cba107427c8dd30b82199c5d342019b9e10ec6c3803f212e375c100810f199d08062d584df08d101f6100811900f911a6472803281fb433402d407d80fa16ac02b8dcf040203f421dcc4b032e353a100c0571a1a015c08b8c2681fb361c26f850f007e425c6eb852d0f4e1e9482e90a318d2016c66780fd19dd01f6100805700fa373c6f08d5300ae362c21d8ddd0cc6197c2348ccb1a5511a602b85c9007e19740bd8d730c922e9c3338de4887700fc331865d03a613e42ba8577190e0d740d8803108d20bec39f843b0d9634ac37a8793196911a62748de50c9235cc1318cf3020e309a21dcd53007e1cec851805b02fa33cc0838c4e80fb0804287803f0cc6197421d8dd51b26137c2348ded03a613e42ba8c8f1ab60d7401885cd00f911a626f850f007e170429687a52146016c67b810718ae065c6ad445f9972363c02c84df16f510ee287803f0cc6197c2d285a10a3e10ec3d2845f1a3a137c29685cd1a2d117e150829702fe061461b80b9040510ee01f90a300b610ec0bf8185186e353c0838ce28877349c66f81071866065c68b441d80863da2100c201007e197c33c85b51751080602b803f0cbe19e46a985bd175101f647282fa80af02ec06084f304420a5c1508209007e015c6388c8f18c607b41ca8a9880af13cc11082970542082402b803f0cc611a4330828f08be115c23281430402076c77380110012135c4fe850100fa))) (q (q (ReplayFast.packedGroup 6 0x46bf8003006236a41b0802f005600fc27282fb0e7613cc17086630cc2050c7ce8ee70022135c28c80c71a4236bc0c0824b1ad500be00183a10b8e000401f82a1051e050c01784f3183a35fc6218eef006236a40ed8361006636ac5bb80b1009500ce33186610a26236c26b4031800230746bf84f300060e842e3803f0cc6198432f814303a6041c63e8dab06c6236c26b85150fe236c2017c0010066310c0008da51a8e023c000803f000635fc6d2802f1b52351c0188c7d0742171c01b8dab0bbe02c421b804b872232b201bc0010006369401783a10f26179418f403189be0554366808f1b561e4c656402f800235fc26f80030742171c01f81d300fa00bc63e8d470b5606c401883630f761cfc82e86cb0f4e1bd4656808f0f2636ac281852c8067050c01980370096314c27c83f11a59012e02580510166012c02b80510cc637b428e84df0006197c3dd905d0f4e3ae401f852d0a12432c697405185d6198c330814309f20fc426b851d00a1015e17586630cc2050c6c78d9309f2147426b404b8286012c6c784f907e211a2025c03f0a06000c2db84df0a5a1e9c82e87bb028602cc0e984f907e20eea01bc03305d6000c1d085c7007e198c1508661052e050c6ee8d8b03a613e464383f109ae354c1b18d2b0a3a378410281eb152d00ce01f8033009600dc6c580b7196a02f46a986cd190d00de01b90cb08d100de865800306c2170c2a382eb0742171c01f86630cc2115c232814300a2147426b84fd006e34dc02b8d2707e60f6c2f28bba80af34dc22b84650222330c1fd825c806f14240bf81831abe34fc72582f720ba00da028cd3302fe356a025cc4f219634b2019c033186e000c0198c3f06c216c42c085470742171c15082970096177c55790cb040900ce00185b10b02151c1d085c7007e00cc02b85df00a216c42c082a1052e016c05882090f8205fc68e405b8a8e0a8414781db18f20d940e08a4480af00fc00183a10b8e16c42c085470742350c2ef805186c22dfa01bc7a70f7d00ce00185b10a8e362c1b0858100060e842e3803f0bbe2dfa001c00100b6000c2a38037006601440618c4e80a330741c38c42806700dc02d8003000200fc331866108ae1974232814300c635fc6d282e109ca13cc03f902100ae33241fd8daf00660f8439d80c700a2135a063c5010a26145428c8dab1b62348429b85e9027a1a8a03fc0011ad6064c6a34063806e30742924037806e016c03f80c70186018c62b40c78002030c621407f800201ac865805f832e30aa01bc05b006e017c061807e80af198432e84fd1dca015a03fcc37219630aa02fc0011a8d00de02d80030a8e00dc02f803900ca02e417e80c72086057a02fc05b006e065c0bf90cb1865012e0f081eb0f8230ca01bc001000600fc26d8d7f02aa31f40cb80bf1885000e000803f006e35fc6d484f91a8e017c6d2807f188600e40b0822f009636ac2dc81951ad6425c1248daf00063322025c07f1886194c0d881d318fa00c402f8da51a8e00fc2ea807d06ba012c39f86cb0dea32b43c9808f82fe348203fc05f1b4a01ae0cb8d4680bf13e461d85d91a8e00fc150829700fe08846908dab040a07ac29c403782860bac60e805f1b16377427c83f11aa634ac0be8c4f0072019401b816080c7432c035405fa196017c68b8185018630da02fc17f032e030c619405b8002366c02d90cb1a49016e0008d9b183a36ec0bf8d4a80af1924089402f8cc619747a7400389be00cc2e8905d09662e12000c05700be000c0008dbb005e371c031805a80d335bc0ca8d4a80c700fc0e984f91a96065c0ca817f188e35bc69280390c5210743bb8dcb09d2333202dc00300ae36fc0008dbb00b6370c02f802f1b8e00fc6a58197032a311c6b7808f0f4e4174019810f1999016e00180571b7e017c0008dbb09be141c01f8d4b032e05fc2e28c471a4a18a428f8dcb1e1203f4676402f9a96065c0ca8c47212e35ba000c00300be015c01f84f3005e3b9466680010c8a3172017c057000600fc2e384f3005e041c6e18d4b03a632045c78cb100d2000c02b8dc70b8e13cc01781071b86352c02f803f05420a5c22b84651a4a08140f5817b1ade408466683fb07c22a6a017c4f30006017c02b830f007e198c1508661052e115c23281431b7e00bc6e1850d0a6e016c26b85150a32372c692805d00c632046a5820503d605f40bd8c471ade02c484b90211962371c66683fb072a0f7a031c13d09ca0b8c0c6873b21461a8c86a85e91b6e19146e3405b8006015c6df802f1b86352c2d980111dce0a8414781db00b617840318d6e805f000c02b8dbf09e600fc33182a10cc20a3c0a1851309ae00447738d4b03b6016c0178d6e80b7000c02f805708ae1974232902105f233341fd8dc707c2014633389368007017c02b85c7007e198c33081430006016c279851309ae0044773810705420a3c0ed805106c2236a028cd5700a21e4c697817d0162314a028c0511971041e331865d0ba615d202dc05f04020d841b1805b1bba074c643405b8006017c10083630cc6198432e865f07ba016c0e984f918e20eec63190b3064a0e3c083405b8006017c100836307ba141c1b083170b5600fc02d838f08bd0c5e02b85c700fa37741ee831e8403015c2e3803f062e01f41008ddd096a354a100c0570b8e0c5c03e8003007e) (ReplayFast.packedGroup 6 0x764752807386ce20f202ec2e900d200cc26484c10a66011c768805c80d30cbc0c58f4280bb3d7c8119025037e16cc4274047808e401c197901e808f0cd4195900a80670bac01984c900ba011c00a908b00d20cc40be8f8e80d30ba40be8f8a80bb011c01982eb05d2015e7da83311f7d012602488cb0d2225ba024c69900f9011e019834706760ba41758035002a3ec40be90db1f0d00d67cc833b06a20d1c80240338092199402385ab0066130400f801105d2014402e8e5d00ae17642eb83271cfa38fc73f816101d2139429b8e1d1c0a06fc2a887b50d6a00d40c382391ca2191c740405d80920bac174804700661304008805d0bb201a419381610c8e385c7158073065a061c71c4073830e38ea02ec2eb05d20174035c32d0672397a034c04900a201ac023803309921304175801500220ba417785d9064e19b40b084511c2e1084320908b1c5605d471440518c2201fa024c2eb00a201a44b1805f128201cc0248e6a80e72504175801f002a0ba440980f901e238341968e0a80d301444ae82e9008e00cc0398069065a0ce472f85d90bae398473186670cf2399431d8e6680e701444ae80470066015c2ec85d7214e39fc31d86791d0501a617582e91cb20d1473685d90bae39bc73886670cf239cc31d8e7480a3014417586890d2e235c02f88bd086639ac031c311115d0146468869112ee014421980b280a3011c01984c9002a015c2eb8e3f0426422c43a80bb040d00ce019805080af0bac1748fd480930c4448d4047808e0ba417584c1099201ca023c04700c60ba417587ad099e132417682ef065a015c02480750c221224035846d093e01a42d0843512aa39c203ac04905d60ba40238063065a0d14736863b05de01d40478435018e251c499842701f6419a063c68d0d2625dc059c05f1295023e26784c909820bac26982ef0f1e25044ae84210d0e127c4b14075899e132426084d308661e3c6f1895c80930efc019404780c6133c26484c105d6134c02483ff00ea0cb4219806b0f1e011c03f89070aea25742a48e6e80eb0bac735804900ea0c4404780471225023e1df805080ff0ba41778dbc80fb1a3446b407585d60124735831112363a0403183e11c0a0f4c17580491cd60c440288075123e1a4c4924075803e00440748c9909120efa024c2e905d61324260804900e73ffc2998e7a80d324cc497868d1275012603184cf09820bac17482ef065a0124035804707e6121c2ba80691cdd012626082eb00c60cb473984cf05d20bbc039804707e6114424380490aea39bc333896912ba1a344bb407380c60f6c499892f0d3222d2035d065128210c449740699202251c2a4894a80c70ba426084c91cba0bac72c83390a66397a02fc49f0091017672c805b868a39b202bc2eb05d23614620405185d60ba40288e5d1cd60cac73b405185d60ba402883370686400a028c2eb05d2401c1989014809720841b98874806700cc17582e9009501361a48c348097012c72c83331cb5012e19f832d1cd100ce1a3803280930bac1778048808f1214301403f98924162019c2eb05d20d3419d9000806312ec2628578805f0f2463090ea80573e4c7204003922e203c0528868800300040158031000600bc6db800109b200fc0198dbb183a145428c8d9b1b96017435640338062000c034802f000233d412584ff083a115c2328032806f18cc210403387ee106a018c125000100be0008cf5051e0a741f78003000233d412580371b8e00cc26c80310a46372c26e85e90cc60ba433084ff2166370c280822f007e16d4017852c806f00cc00084d90062198c174866109fe42cc67a824b0a0208bc023803f141e106c1e980371bda37cc26d86670b8214b485c84ae806f0004256835d008e283c01984d90062148c28084b1036200fc01b804d0b82136c2a987a90a5900de01f8001095a00cc32f85b50cf20ef45d4403380021364018851900061ac2018c003000212c40b780310c9636ea018c003000212c40b78d06805f1e9c85b860100570f4c20d4003800233d420d800301ce0a3c14e861904a5000e000841b095a000c27f8465212e107408d83fc80070004001802b005e386400084d91b4a14646a3817d1a4100be015800300d6050c00084ff07e214a401b802b8002000c27f81431a26310a001c02b0742198c00082e90cc213fc00190b309b2148c28c865f0bc600bc0cb8de11bd216fc018402f8742178c32f8d531ab6358c668803080570e84331800105d2198427f8003216613642918519189e315c62f8cd1071a178c32f802e8007000426c84ff0066000c61b80730b7e313c2898c56800700cc01585cf0b7e07d4000800309b100ae019800109b233d4025802b1aa5012e28985bb1ab500ce00084d9007e00cc0258d531a2e144c6ad838d211e1f5c3a5404b807e000426c803300960144001c51300050146029800109b2140401f817d1a660e3418d874b0ed6420c255404b85420a5c61b8c33189e144c1028c57071a07ac54c4037805633d2019c529000233d40158d2c80630e34017c67917dd00ae03a82a105460a5c613819703b9000600090cb005e000460e805f0a41000e0be8d2a800300040018da500d600ba001c02f000235fc01580030742171c01f814309e600c46d484e506c20bec39f87b1006e06c402580331b55012e2d890f8806f)) (q (ReplayFast.packedGroup 6 0x80a1f0c06b1cb10f7e0c684ad14790f7632c847b0e4d0e76188839c870f0e1c36e43bf835e40b21ddc62f0b3e42721dcc47905e60dc21dbc6370c6a01721c8c2ed06d10e3e24f867c870f40dc1b94367a0260dca0aac47d01b6055212fc26304be3df2130cf0104c23bda1b2c67108a21164340904901e50d8e15f8613198d0d8616087f31bb6417c2af805c865f14fc28e805c864b0e4c42f8289050e424c33f859701210c7e1e1848b0825090e2488243095100460088724863700443bf43178022336217fc0111b110bf60088d8c85f7004433942f980221b22177c0111a110bae00882fe85d3004439e40f3802203ca119c011046507060089114816700443424097802241aa048c0110c3901ce008855880c70044048405f802242ca02ec01109ad0086008802080971be400484a08093127c318867c807700ec1834033996e1cc200fc2990516093a00dc0110126025a00ac5d90cdd0046059804b0166004434888f9002a110c059893b08e201cc487805f002a10d41d784410952253c3ca892707860c4417740118166228400a82eb00220ba400d804b006601cc02484410886229c02e801f148220cc04d808d00c63a8a00fc8a1009601cc00a84430882007a039c04900e600ca0c7c1a90e89061e0c38f271e72064c7104187830e39540c48fa8830f43740c38e42831710e40c78187031605cc7c2418f838205d40c7411b8236041421342f780c240f483141d39e1a3c6c0be8e1483833db40bc8fa680bb0174450401f838200cc00f82eb05d2074c348890f124e24ec44d894f05e6036c1888ede83a70bac17488a7116a21f403182f301b63b7a0e0c8a10d2223e2019c03312ee1a5c46b40338d2200ca047c09d010a031203ac2b7038204aa034c2b708d5017e24784911049012e025807500be01a203fc7631a0501d602f869900e9017e047842d00be0bdc03f8699117901fe02581d300fe10b4245808f08ee017c17b83b504b90bde23b804b128e23cc40c890909160ebc12e406380c622f20fac0f118a9074e47986991141023e04781d3075a0ed447141d3809623cc1d4891e811f110c23b842d00be07d425487970dbe023c4958d03110e22f434b80bf1295023e216847703ea12a43ca90370d8201fa031c063114101fe02588190d322002028c33d1cb5012e025807f0886014203fc05f20da012c039847703a60ab4047807f11f6245448983af05e6122c1e184a90f2e1b7c3b9857b07c621042fa818480ff017c025807303a60ab4047906d08ee12341d484a90f2a1e5c36f807f120224ac2bd8d03108a2904443407f8ebe0054039831100fe23fc1aa857b072e210c2c081850ad619142ee407f86221dec81b83c30822188c099807f05df0bac174835505e635f43aa408fa0da11dc47788e311d2236c24583a509521e5c36f812b1a06023c520887e8097017c0e982ef20da012a177c443002a1a5c47a404b80be11dc177894b124a24dc47a848b06220f0c1d484a90f2a40dc3bd84110c4604cc02542ef8d2e074a02fc44100bd0bb63ae879885470c441cb40fd85b203f214bc8070f2d08d62c0839683a7200403a8235115e12340e9842d088222f412ec4a904931e5481b86c0846b11d423988d100e6229a100c1dd06e507d624684911015077637484a883a722bc1d488a0837b0dcc1aa80a5074a42fa0c6c61908861a820c2c2c10ad619ba0c1c2c1218905be16382de82bf053410c8f1a80e70ef4244807282ab340c3bc83e6827b09dc16f40b981723f8c7294125841e044e0cf80a50ecd04461d3911a803f007c00882e905de03a430884871a45041e09a90b11a0503f62cd8208817f122464c40b381660bac1748103022e04644098441128223c405f80f11e0638241988f04818f184c15f8252817f09dc46240b99fda0cf41a48fdc816b3cac78b817d1c4502ce00a88f0811f236c046883680ff20241b9885c80fb153c2f34075802a2282039c2ed05d244f2034c01511e5011e0c581731f2900ce34488d0802b00cc023801505d60ba407f8109118a10cc21a88bd005e22d2023c047002a01a4175832d067e01cc7f482dd1f7901a617582e9002a01a4039c115006501a603482dd1f620ccc7d9406985d60ba405a83331fb9017645382f31169011e0618032802b132426082eb002a0044023816100ba09ec0348feb211605ec7c740698066030c0088015008e01742608161099209ec034832b1fe6422c0bd8f9080d3132400a82e91fc2422c0bd8f8a80bb00cc17582e91f7e030c02e404785d6011c7df82eb008e3d3426482eb002a05cc8458f8e808f0ba402380691fa20cbc7da4069808e0ba4034805d09821324299803305d202fc3c583bd03b23a747da80731fa501a626084c9008e00cc03480bf0f163af2034c2e900bb3f2c1958fb4808f1324260805d008e1e2c034404780660ba4023405d80660ba402e80478186011a02ec05d09820884034c01509920bac174806906561e440b9808e80d3132400a806102e6422c7c8405d806601742f080bf03b21324174806900ba01d400a803301720ef403f817300fa023e8458f8a80ff3d8c7b08e951d7607041ca884080fb05cc0c3807d037e06f4753407d8992005401982eb05d2210441e831105e6211442182352116191c7c1407580660ba42ef900b1ebe408c05f83bd037e) (ReplayFast.packedGroup 6 0x3c308909f088637c204dc1090031007600c809b000616840a48363003a03a425080b1016a09e44458691112d02c600780190006134426584c3028a051c84f856913fe0ef488185e1050e0e0c2d480b1040503a60078019028a050c04d818b000616840a48363003a197426884cb0986141c1628573016a122484f856913fe0ef428491030bc20a1c31d837f08ba430205ac1171f4a030c32484a71f45026e08a801880ef12242b483bd0bca191c336401d8432043a00cc143028a02d462880030b4205243398019096a01dc1de85d70bb2140c00e80bb0c8e190410380150ab20a1c33f4077816a050c0a28c51003212d40a480030b4219cc17b80c5013a007413886470a12140c15682c505be192439787f509461d3200ec57303a500660078143028a02d462884c3000601dc88181490b4219cc2658013003a006404d80e9091215a41de837f0cda118c22e86450c76191c83c842101f2047205ac0030b42043c10c80b5000616840a28149028623043398879029a065c0bd817d02fe16cc07f8e1e832f05140a18e110326065c2d98f1501ff192c2bb8e2e816b000c2d0861f016a043c84f80fe821f20bc42382130d22209c283885081ff05140a1821910f2140c0a68df702fa3a3205ac00300ef16840078019213e026a001c00300ee084c08780fe80ef05140a180b50316000c46684dd113a23040878857041a20bc2df88a3075e051c264807709ca14b481985d902120bda05ac0b5021f132428384dc816b000c05a821301ff21c434b8868816b000c46686a3099201de11288c10a7e120c15d814710ae050c106882f0cb2004c00e80190ffa124403b86dd0fa63edc14d808503aa07641438547041619a445c80f9115602bc11c80f1014a3ab203bd0370e42079409b40038992000c05a8013099641e431880fb1871000e07f84dd016a051400981430032043c26486a10a0e02bc03b800304c21a5c2dc426190e2029449040ff8996004c19480ff04c209dc44e88ab062222e2130c0b50212074a07fc14502863c7c7b881751f4102d6009801d016a132407f8287041603e207fc2610ae6040407f81d284c305240a183c4816b050c0a28553028a050c05a8ecf1db605dc0ba8dfd022a3b7205ac143016a3ba413086a58c82050c0a287491e1509860a18f1b04c20954795823709c902d605a826102860954352823909c909860a2863b04c11a960a28f7b02ea3eb205ac14502860454352864701691a9611c827b09c91a8e13d887889cb139443c453f858a14fa250c4a111a60b5c3fe46a18ffa207434b880e8ce709ec1b146538d32203c49e84e9111516c64638943111e2054274c2a90b61135626884cb0986135427486531181156619385590ce61a444858851112e1a1613c8f448ce7222c13c86488ca7257c347878e89bb134426584c309aa1374460876912b1192642384671205190e04688610af518de46388c10766228a281c82f011a228a26fc0d307ed137626f869709b9137e466869912c9132665584df0a06234a0e9c1450286074c2d984c888470f2421e90cb084518d6258804307f118a686590528c3b441c837867c87cf11f406d83e68c1b121c308885f0ac6155c338864d051214bc84a805c8c07005c682447f88fe0d54227424b84963b5a08fc11f00c60a7a300ccf5070504b6069812c8bb709ec063443988720c96308832486830aa42ed431f885e0c7a035c33b00d501361a0804c876308441d845b5857e16d2279c5d31bf5117e243845e85430a4c15041ff89e607fa2b0c5610d8d17f60008cfe83670adc0d941c78562071a06bc73501ad176e1628ce68ba312543954041848e01022e7c2912075172e2e48dc48b8f0aec6854283859a0a0a2e2c2d518f50dee221837a85d309ec6dc42a185420ba22e1c49f076e1a022d0c2c10b4116fe04c8a308b7719746ba45b990ae029445545b785b20a922dac149028644aa2d9c1450286074c0b981891c4d16c61648d770d8116b62fa841a8b4b09cc1128d9c8b4315ac80e4507828a051c283457d84e6119a2bcc10b1e2115de4588435113913a627488d30d1a231a2b9c27504ee21e22acc2cb058e21da2a9cddf031514fe16688568a7317541034533855a1204094450785b2141a296c14902860af412744e589ca222a0b3c16502ce30f2292c3c302a9148613b86d08a3f1cbc39887210dbe06e48444519841e0b7a286c6dd0af514262448d408a0f166c10245038d122332274c6990d2225aa272c6971125137e34b869112e5137634988c684c3137412f82611df1097e133825f1ed913767d7825f1e01136e0a68f0a89b308940cf86e489af067c39084d38dba340a25ac14502863a646fc81771d1d02d605a84b51ef605dc72344cf9e2605fc7af44c99c6e05dc7b644c18ae60b0480e44b5831205cc71a446989a2132c34084690cf912ce26584c3028a050c257c533031512ae3138dc889430b24165882288d708946b0446985b2168a232c5fb08350cae19584651dc60d0c76f446586620cdc770432b9c0237fc1958e0288bf18446374457893e351221dc491093a126c5f544398c5e18ac048885e886f09cc6e6441d8aae1074341845108ba417c1458544883b0a1c149905f08aa151220dc2731b450fc61d390d087df0aa410f8d648053047c090802100524532119c2090466))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123c34484390eaa233c36e82e311760be4250862703810be6243909f030622942bd883085c70bbc23b82e505ce1d5436e82e305de11dc30f845f10f6034c7db42e39166340c234887a84c30b84171826104161ffc16182d905fa216417c88ac84c30b8417d88bb0ffe098445d82ef0866227a17ec32f05dd0bee17d82ee85c70b8417782e305f712443ff42e385f60b8418382e30502196417088cf028e0bf445942e385c219dc18386590d3a1fb43db88ad11761ffc17784b704c21b0417184a70dde0ca435c858f07890c1e177847705ce0b9422786f306c60c1a1b8c3a909510d8e10587ff115a0b64251430785de11dc17282e7089e1bcc45d86c10ffd0bee17088c885c70bbc24582e705c6105a170c2c505de1a64348869705c20d8c17d830712da11a444c8371086a23da234c441188a0c9c309827b00520d863198650860f0b8417d82ef0d2e1a4434c83630c620bf42208307095e2242183c2e105de1a5c348869906c60bec17e820b05b221bc40b8371094e0be448e42fd84160b6414382ef099627fc1838371094e10d417e430785de220c3fc885511020e9417c42fb85de1a6434b830706c10b86177869705f60b8449a8949085e122c130881e85c30bec177869905c22514498848b085e098440b42e185f60bbc34882e108d2132c17784d1091613541b884ce89ab0bbc24582611019134649483711109133e13087f88997197464c8327057e184c22984510ac6155c1b28077052217cc33e8597005111a61778469125210cc473446985de10bc21a88ec86e30bbc68180db0dc21dd423442e185de0b9c49c894d085e132c42982e1121a12242b48c9906e219b2265c2e7030a29041b8c5f502aa2262170c2ef08ee0b84172808d0af61b8c370875d0eea0dc4234854701b60c9c44c42fb85de1a64348869708ee0b8417284cb12ea25b4243885f213e060c2a3890d10a6023417d857a89970bbc34c84cb028e187c4a28891028e0e4c160884d043213a440b44cb85de1a5c34c89671292130444a84cb0c4610dc40f44cb85de122c099881f10e6248c13084a706511306221827b031a28f430c84ff0ca201dc1ef85930ac212c217dc2fb0dc50d8e17784c104160a1c16c8307072624c4406886313fe24441b188fc860f0c1c4b344c1927225d44b684b390be10f400185630aae10a6319862d00250bbe21488c305de258432d82e105ce0b94345868f12b6254c260890509021d5436e87590ee212cc44683271482151c424808d06e112ce24084cb1092060c0c284870bea12cc49644cb89020b84172808d20b60dc449684c38a8e217a260c2ef12c2230c34789530d16256c214865b05ce0b9484f84890ad224b464c866d08fa22342fa8755098110a6177842912c113063b884b285df132c177895b098224fc4088497098624b47578261111a10b4257c613095d132e260893f1022125c17382e30c46105a264c20f0af9130e177895b028e254c46183930582212410e848719322234260893f09d220421cfc581013a0e7a260c631093e1a0414382d9118621ac260881105de256c3388489120a19bc177895b0a8e190c424818512a624641d383288983130449688c305de256c2fa841b0c262232260c631093e1a0414382ef0726256a25ac59308390bbe408891911860b24241865905ce0b9424d872705de1bac1b9886b05b2082c078893e89670b8417380db07d112be13d8650882f03c4360909b082d10e6348843889470dcc42c44a1917610bc459446985c20b9c23883e488731a34464442989322462183c49f12b60b8c172913b0092248c43983070b02207c24680a5073e41d409b43c585c60b942468396876f165c0244363874a0ca21b0c6970d2225d2197c3ad1159019603290430851070617382e303810ca616982f880bb0174007830307e908e624b8238864b426c20943178bc2181403142fd85fa2012183c2c705921fda0e0c1c10ef90bfe18383050012410a17ec85b11c20be605282f885f71d741b842f985c60b9424d9077026d0bbe17382e5089e1bcc09a426185ce0b8c11cc0f108261e0437986c0808f011c26741d3835233520e0c2e505ce1c9a0cbca0b0d2227ea0bfc379048d05262b585e08087010c2754003800618320a3c0030871047e001811e828b000c2e1414380060c92087c003065d03fe00183b681e7000c1b0401b8006006a074c0030be102d600183168167000c17f40b180060bf204dc00305f5025e00182f88123000c1774077800603ca039c0030381018e00180b280bb000c04b402980060242010c00300e5006600180628027000c02e400f8042000e007800304f616d2007c00f0032026c03b84d5005212cc00986528053006426a800f013612cc2d880138c82127c234400f80ee006426a8003001e051c00981490432084c10f886d10960b6401485ba81370064001807709aa05140a381490286154c10c8213043e4584436884b05b216ea03bc0030032231c0a2814300ee026c08086a3016220bc10d814d18a21a9477440b1800600640a2814702860b0426081d50c6e030417b409b83a616d42b940778996130c0a28143022a12ba00ec58d0225006600c81170006168400e88c10136003c05885770986440c458882f029219cc43c814d113a05140a18f231e263d0c0bd82f31e6a01dc45140b18986) (ReplayFast.packedGroup 6 0xdca407c2c7101d210e1d18366908303c4850483f8556340c36f873104323592191c323064120f611284aa8ecb0e8c3b2483b858e20de10985218a421b02419cd0304f2386a418c2c90d0920be16284c8904f0d540528825874619d20e2c2b1033e08340a6808d038a15ea2ffc5ff0d8100ce1638273044a00cc28c4823865e0c9a410c3870af5207e240854d011a15ec8148110903b083c2744819890240aa40bc2790552352240ad009203e0d1c73c43e1a09600d41f043238a3a0c2c10380ad0645074628e90cb040d007e0e8801e902710c462a4811858a40dc397880f84ee1daa406c72f0a31202e29880128ecf2d0c34c8bc28b7716ec3b3480995f60ea457747f5896a060c0c28ddb06da11443fa4807a072146615582c70a310a5e2548297131120162f38be0900341cc4dc444f889e2d9a3ffc57b143908061d282008ffb105c5b347f9933a14944d947f7932e08744bc47f58c0a19f41b2c59700250c6e15e865f0c260c9c6ed855f06c9047e32f82d911b206a415e80fd220a02ac08f801919060c6a3f9c2ab0552286a3f8c5e717c91fb617d8b4e8faf1b7c3cb878b09511d9e3b38b488fa3053410d854b1e4d1e1e1d48bb487670ecc1d287870d222fba171c487229e0b8a3e6c7cd145a1a5c53847cd8d221a24515463d8c7a01423e5c3cd19751f1e3e38a2d0d3229ba3e3c6910d1a28a23dec3a50f791f0e05580ad001d1efe3df86910d3227d23dfc9b90d1a26f22d0c5a10d221a5c4fb47bd876627620fcc2cd02ca07e23ddc57b075e1d8a3dcc48d14a51ede1b98b128e0715ec0468c76839b0ae42a786590af6023436e86e318621c8438181cc8f6b0aec850829b01a602141298d5503b51ec61d28762837b12440de47ad8f521baa3d5cbb307522e023a8c3af074a2e2a18ec75106391ea616a865b1d150a063af903706aa0e5c1878421084e0f040758755050204d237bc5670ded07a605d81e88f4f0ebc1d98ba88f4b15ec4c345bb8d3216ea368c2c10da111fe32c847e84bf188c12f479b8d4e42620e9ca4103a5059e09f81668a3f0adc28f413184e604c206bc2ab01ad1e4e5c183b517a11e4616382cb0592266a3c7c2c70592265a3c5c78b167e0ea4597478b875e0e9459847898af628823c3c3a507662d4a3bfc77f168e0e945a9477f875a0ecc59f477d96ae1a245aa47778af628b236bc6d7000d1dc6246849113611dae10982de8ed31da4549474b8fbe1d7c3a547698d122a523b3c693168d1d3e59d868916791d365b0868916bd1d2e16a858d0cf60e5c31191128e932a543468a908e871a345b04741968e1a345a5473f988a185c009473d9d9204aa39dc49f0c3918ce39e80608b471cec2d145278c66149a230c4ad08c2075a180c48506020fd239ecec51ee605e47e6473b835620ea39ac2cf04851cae2768d0e8be343942f885a28e4b01441fb46f588521942023c0471e463dd40bc8fd08da318b437a44bd897a0582277cd1103b505f60be84ef03261b422dcc66f0b72194201bc45308a200da37ac6330c7a1bd2380c429016a1942366c6550d9a195a122c24505491bd62a2866e8dd312ec47546d182f638b2366c4fd08511b2e0ed84f903a91b261c38d028d8f11dc21a807e8d6b413c38046b396921a245a546b195da1a24575434586a20d1472d46af876e12d400946ad886a2eaa091c355014a048a353c6a70d321a4434b8c188d530bac89c46a78d4e1a243468b708d4f2dcc3498b748d4b14bc00946a38bc6178429780728d43185c29886568d3b06ac00944fb8a8a0c9a182c0170cad010618284fb008101be1e4842100de4322329c48d06aa0e941cc46499366340c4ce4637887a0f2424f863108ae18dc1c7463b884a18de21080f71e4118d65b08d0315d9186e5998d0315b918362b5885e8c072be406d8b968be306ac0ed45b78cbe06a42db45c3820219520bece4f1f0205f47d145bb8d2e2f3a1c8c355072101462298ec0809b45140268051200116e631685448b6b0f342f9457d81ee15f22d9c47508e62f4a2d8c3c9090a0dea2d0c9bd0d1226ea2c7c59b0f1115f607a800e8aef188c099457385820e4a2b8c3c1205d158625089b483a70b042b581d3030910762cd841d22761144099862f0c5615640148d3086db376c03b42ed88e610d417984a905da0db22acc0772139154e6ed80f30fe6025c317909c8a8b15c42af80128a87150c34c8691181d150e5b2868d16d10fc62c283f08a7f148c31c452d8c0601da283c2b302550dae179836a8a070dcc5a744d18922140a25cc4d10971140e24689d4838316540d7854482cf07040b344e583821aa2003c1c1000d13760e086b28973070425c44d583821d0a268c1c10d5d133e0e086a6896f07043e344af85920b1c4c944a388f617ec38044a1860e2d3a227c6930d2e2d9221cc2251d61105e344869716d10f165b3869118210d8e24d8bde865f151c32141e38dd61bb4355871d03c50c1e24d83068653059413b82131ed90c1e2c280a506e641d41f842fd8af6036c112814d04ea33c217dc48f074a0be61aa8373014a163485f415984f60562177c15b204e18d2173c443095a0fe2172c3cd00250b8e24f83c9090e1974336905f0c360a1c14681450a861a0a170c2c102d20c1412384fb0cdd098629780288383098417082ef08ee0b9c17288d50cb6)) (q (ReplayFast.packedGroup 6 0x2e44102c58d06aa210a0f2cad517fe1b245f541cb88362ffa063c0a9018e10740e5848103ca285453584690c3e196c52f8a57146a12541e18a4d06aa107a0f2c1e5134a09ec30983270ce6158c1488299045600a40318c590409079620e857b0dba40dc0f284e1013a0bac67083270ce6158c23cc29107730a64115823285d70b147a241e5964e11e42348c0a8397031c0548143130a09cc112841d14d60aa416284cf107a297c259844114ae036c20d8d030bea1b7437090370e321c4c66284e1047603ac04e81731d6e188c61c80510c9a432c33685d3040d04b682d80db19e103fe05d85e0818f02a407f80c715aa281432d8481011a04b453e832708d2187c2a38ac915822a7c24a83c307720d5455c412d940a0aac1128273025a12cc560905b01b61b843899134825b09cc1128ad51592189c6e48994818f02a40f280c7142a0afc13d84690726297c52b8a351e9610c417982771fc2040c4c280f11e05031e05481e5055a120407f84ab0cb60b1c107819f011a0bac13d83270a8e072c798870504461aec09680c6895729ac4118b2683cb02a407f84ab03ca29aa290c2250cb61b4c37e86790e3a3ac2267c273055220f416f8a5f0e6212cc36f8d2883cb09cc112865b05520b1c4c2883d14be12cc52b8d030dba1b7c81b87210e6213840f282de895708bc175c2c7041e0baa0a2c213102d03fe07f8a050286132c53e4143858a1a1207fc145130a03fc2658a1481ff050c52f80ff14ae340c36e82e3a06e347a07fc4b501fd050e21b8eaf0c46050c52b4145858a12aa07fc2e30d5e051407f860b1e6d12ae10784cb05d7338423341c9900e0dca054c0a9029e2d145e486951795053e05489cf01522d145e48d3b0152053c2a98aad0ae60db45dc8b0103431b245d7414f81522f245a28a43043a0aac164814f155a45042908bc0829f290c1d88bae81530bac33b80a90f35043e32d83c30e523282054c2eb0cb612ac5b589b7093a16e4054857316b6053c309827b021e2d8c36083c30de636ca0a7c57316b60b045738ce1044a3abc66e8b630bea1104338810f08a6114408086d1084902a60f08481093a0b5c45f8a270282153440f908904360adc36e8703039240dc0d0814f198a04dc02a80a90d9e03b426745b9895626dc5b58a8f060e2d42255c2eb05961a3c4f685cf04ee16e4591861304f6043c60386c109561bac11186df0b79043e160810e8b7315cc5fd82c1083620f42dc85f5180e046408086d100a219c22e7ca6704ee3d122dec84f0a6516e62b98bfb05823abc20d8c070bea043a1b0c079001d043e22083610b71038e2138051021e417a06fc0df01c6003a175c5bd05d62db44db8b6b16de2d4432c84830a920aec1aa8307074e126c54782cf22822d8c36080f10dd642843ad87d50e4e034c8868c8907860bc42fa8b5b073f110c1fc42eb8b7a120437a82eb182a27b46098be7059219641aa849b0b9e2b440d49141180e1b0407886eb21421b7c39380d310320f0c0428bfb053e0e7c591815908121aa21cfc6c10dda1c7437786b901e20b6424d82c904e6089421b82690c46102c0b1909d073e080a2e7cbe709360d54609865909020dcc3758727078220ec603849f0aeb18c402484410c750bae6f585f3060e35c43cd865f05b21a541058c090d821bac36f88190a660214069829f07de2c9476981590f3e0bac2ba84c50b9d0fbe36090370e5e0b241f746f58f46212c3bc82d90dea299c4f6857b0dba40dc1058d788deb17cc40f8dee8be71a545f445bd8b7a26dc5b58b6f16a20c1c40f8a8f144e0b041c9836d22822d6c5738eaf16c516f62de8c1513e23a4c21d8beb103e29ac4288b270c2609ec6ed83270abe17cc60584410de921461608ddb0ae62ffc2f98d030836302c36e85f5088240dc338866f026a114c228855f01d610a421245bd8b7a21444f68be70ae60db45fd8b231a061b7481b837315a245047578c0690a316f415688510ae627741b689a51a061b7c398855306da26944ca82c7042e35921b6c2c1064e0c6c309827b0abe0a44129836d021a1942428c5bd10a2154e16c855308a244e4340859d06d921462b982c909022144024849f041618c422085810522215418383a709362b0414086dd0a66340c06985db14f921561568ab917ae085c42a86df0e620b7c13882730ca2184c58648558a66340c06985db161921462b98855060e2b2456086c11d5e1bac4288a7c90ab15cc5ef8bd70d823abc3758b0d10a31b7c18d827b0a660a44427c0d3018d16f62de8a6713da2f9c2bd86dd206e0dcc56891411af10b8e21f83c905c516f6428884f228216f2428c985103e275a2dec2ad0592214440f8a5f0d821bbc81b86b90e5e16f409e4853812e44e22dec5bd054628d2428ca4d0bfe2f7a427c84f00d2207c55c484f949a0c1c502484d84e62c9a41dc2ad1075212e60b869518291de63bc8a670c862b423bcc69514d201a456944fb88823114309827b06c213ea335c6d90c9917ce15686c1206e1cbc13b821f05bd1516229855f0a8a19ac1b685f28eaf0ab427482731a92277223cc9f10bfe29aa0a0c08d144d04fe09f81410e410f9e6e0877907cd0ee63ab875d07710dae23c835507460daa424c52f00e613ba423c59b026618bc3a242a389260d541d182a2839b067c0e648458a62159c2f248119022) (ReplayFast.packedGroup 6 0x2a5436e81f7206e3bca300ca0b158e2acc55282ed811a0ebc17641f7888207da2f9cac5086a2a8a226c44d152517464c789990d22266c2658699132d173e3468a9487170e2c54443cf877a0f3a2deca930d262a422dccae90d1a2bb22cfc3112029160e5a9869316a914a635384890a51157621784331665154634c8b2a879f02642b683cf0b7d0ba615e82e8889b1a64226452999321a9a28dc6910d2e2b6a27ac20f0fd501be3e2843d00de3c8487e4407857a15b41de90c3080e17940d5852f0b51133e1d48baa896b123c3dc44958d321252255c7b10af512563488ad8889b1a5c56b441f8d221a5c59642e984f6110c30c82e90cae19441158cf887d31a5c594439b877a02642b686010b7d0d1627a9050836b0b3c32c86c10dd61b7c35581b505350ce616990f080bb121402e42e3877a15fa165d1251f3a177210ac3e91e3614a47598f6b033108160788ca704ad07b611281650d8203c46534145856a17ec23d8145078610c488b41458bf61f8207cc1a102890036006800901f1072e11286fe834306841a2881483430cfc1a5834d1cbd053e73c8803067239a20a2cec31ced011602283088283411440741398a36004a063c0c7043e084c56840c7951e08545b540a9815205a405481391482031a087c36b20522062063c0a9027216ac063865b0362199430681d3030a060c2fa846f05a2043c5478ae7168a2d6c5a88b370566089406d849906aa16341d182f3028202941cd869f0ec21fbc388875b0d561ebc1208369034a139c2a8410f815204e40e98141015204e40e980c7093a043c5808a7d161a0814579410f815204e40e9860d021e2ab40d08bb8828326dc4e7810f1349031e05480c70fea04e2063c0c716dd04e60548169029d031e05481690152053c52081d30fea2c9c0878bcc815302a409c82bf13fe0504054813905a211a415f8393018e273c5dc8bc1028a2df2063c0a9027205041688469057e0e4c06389b716c62d6c59b814581e2189c4094141827202a4265844c827302a409c8a270282427c17c8144828304e451380c7148504e6054813915ce050417c81b914fa2c9c10c8b0d003a26920a0cae7018e2c0209cc1390152110c001862310be151c84f8147089a0e4c1458287096605044db8b4516c608940e58a8f19c2107c2c08a2e8397089416b865b0562067c3d485d105c61bac0f682568283031c4e78437178104e615880a90272196c0a084890ad20be433685f505a233840e58a8f044a067c0a68d388397196c019841b1581057e13c815e8283072c5ad8b450282416c371875d166e0dac5a841cb8272031c165883f177104e60548139091215a433685f50372072c5b741b9891215a4336860513fe0a1c2b784b500ee319400941398152113420e81b916b626dc5a28a8f16a20b4c24d80a520b61b7481b825702722d8c07584410c62082c1db805105220a1c014905e83730ac406382c51772273c5568baf04e6089410780db06e606e4375444d96de031c5e644498156452a18bc7310a3100a62ab8563005210a43e542f9891215a41de856f062e19b216ac20f102d051650a8a0514ae0b1c0a241c3893a0be2054c1c301522daa0fec2d503f9107e16b80f10c4e42f465042e3944e0504798419b82ca2b52054c1c3144e066c05f80a88337070c4db82e3038602a457383bf05622dbc16b849d043605346708225107a2d8c0f78b5b08be034c5a88b370372160c29587e30dd61bec33d8d9903350fa67d38f9d1e350b8e0e18a8f07622d420f2c4450825070e0e189ed0386079460a841f1792122453382e30596196c1558273044a20f46038c6b0e5e1cc439086df1a062fec22f80d3024e06d40dc41e58386107c5e483bf0386107c5e48a6715a227b424481e504e60b8e64c8b2283cb20d428c41c383860fa40e181e5083e0efc52141e5838628140f2841f14860ab44c280bf142a0b1c13982df05c61cba1cec3ab07390bae03b864e838711240e182ea889302a42448c9908920b140e1821d055a2694112827305be1cc436f81b91a06034c22f89dc889302a42448c99038602a410e82c5038e27943ab89a4838f15bc1c984430c22217c14482872126157403b80130cfe144c32641c38152122464c868f038e070c1568b2705920874112827305be1cc436f81b91a06034c22f8bfe838f02a42448c9903861a3c10e81c6847f0b2440b41c7981613a459341c3892a450424a82c90152122410e82ad1932113410584cf050e0b7c1c987311aa212aa0dcc7110dbe04a4093823b047e11240e181b9038d1316052858504ae448c3f54495815212241568c99015212541df84ce892b087416480a905be1cbc1df849486c7125c1b143bf85b215bc262809b0512167c04b83bf0025167e3029092898b13142cf8558899f09cc2264495a06e1b0424a44ab95820ec45eb449595920ec45ef444d94fa0ec4586441f86ba02a21f4c68f14d50bae34789f083cb085c1078a66821f031c16080a90ad615cc3fa8183030a114c228846f0bea079416282eb13ba0b1406d899513ae12641aa858d021e11044e185a507461d2c387410f89320d5432d82a9044a1694087870f0e2a2e64390875d033a40d41b542eb85522ffc5d28beb044a09cc06d82f3047e1c3c38a87170eba1cb41b583e9010a113468041e58876079420d8ac117ae))) (q (q (ReplayFast.packedGroup 6 0x68621681a085c70e6c1714095812a12ea1b1c49106c51d1e31687ca8e7f125453e406f845e01ba0f1c2cd03c51c061608d5c887b10f438041078922041a396c48b092226d2391c2b1029a1c8a394c9d3074a276a391c275047915c624384430c22217c1fb85470ae119ce3398b5e8e2f12546818a8a8e0b0ef42cd81330c560a52356cadf150e0b4c1b982250d5a1baa381c225190a1b0237ec2251af51bee1d78af08deb166c221913b08b611442ac8531229e1772372c9bf0752272236cc97b0af6267a250c4870886000c42f8611096612841c98287051608cc1e58fda8dab167c18883a902323fa22cfc3a90b3d17462e88a9086b70ed41d68b30824304841ad45038a062a32034c97d137226bc034898e89db166c3a3868f09da15622a2c5450fed0ade15b8a231a06283215bc57b056e2d0406d8ade8da315ec55446cf8af62602365c6df0af61a445df46bb9a0626ca236c789167d0d6e242846d06b60172181c0e506060e7a356ca1f196e2a1a354c20d029a3c8a34fc0f116cd19be511842f144913e64ef842f13cd098615f86130ce2114c337864f0f9e098204bc0970db213e446f86568d1f166c2f0467f81fa04cc14c828b035e324403b467d968610bc5a046738d262d72213d0cb084e422a321c7230bb9019e0338cae8a47116c22883f686370b6418d43b98cbe0b6446c82bd01320ee414f85b687730af40d48099012612ec0ed86cb0772003a150c2a11ea50f863a6869707c106b61de8294812706b4055835b0126020a1dcc0ad0771134624584d0884f148c21346398e9e1a5c3488baa8c33018c14a43e18d223012035c77d0d2e1a445f8405b890a3a14871837f0796008201ad04b07c200d4035805a8be70cdc80c44bf84a21eca01cc0390da90ade15b8477025112ee0d482bd1905128625f84bb0c71116659d83b516e1101e30c869910010f5e3568c0483bb12441b983a903b90dc61d683a9174d0d861068112865f01ec1b042958bc2178c03ac52f004101be24a806f052a01d41b883d7065e09ec203869704262f8c052827710cd101e15f86131482132c33785470c861a44532432f88b20afc3098a410cde0cbc4c143d7892a01bc14a807506e20f5c34b8bc487af132c3488bc686e326d45a1847309220bb45b3841709822d645a783a506e640dc3ca85f316690bb615f86131482187c3378a2516b2151c1768b3480eb0a54037849504f601d460d832880eb101c220807508d231148a385a107be1d341b88c1b0efa06f41aa82fb06e616045ba86eb0d461b7c1ee81e907ae1cda1b8c3710ef9101e220807508d2101c34b869117a5101e220807508d21aca1b8c2fb06e642c43bb429580de125414a8491080e02fc33986970d2230445f18373206e1e542608be309422e7483e83708ce702fc5b3841709822d6405f8b6708ea12445a78373206e1e5459a83a90be710d425444cf87522cd2250c47508e22fda203c29500de125420385b1099d101e52382d309421df420380a506e61f3437787090be3067c1069120899f1a4434b8a470922182c5f88c0506e611c481b8795099e1ab425444a1988a0edc02480210b26004c29883bd0bc90a560378a47052a26d422cc69713d10a56523860b0b4104ae1498287218501d66228631076e01242c9873f002614c4326406f892a1284037854316ca1a5c60680bf064e1d9c2a3864306da2982037c06f00ea04ac35385bb0092160414a8697054b06f45f64295837a2d4a095c06f00ea0b4c220827b188a197415f861319320c9c27d81f70cae1164237854700620b6c3e384ed0026067c2a082a5044604ac348864317a104ae5a38b73011a196c15b86e5025501d613d87bf0ce61862037c0bf0c3201bc34b82ad10222fb2037c529017e186410582950cbe18c424f804900de17cc2c0828716e20aec13d844103ee19542fa851316a60dcc37586df0faa0a6c334808500ea17c4514407586e61bac36f8075022519de5a983a916711866400869713e5128634c8619089e26d405f84a10ecd186634986990c3219dc33e85bb060e2d5233ec27b0d1a1a6430984fb03ee28b403487408cef09ec40087bf0ce7184c0fb46198d261a6429480bf0c62082c0248801050e09ec22086550a262d541d88a2b013217c22f9c47508e230022e8c37316a5157e3ff8b2e8a8b151410b820f130d15164dc821112f914364dc83ad136112560cb8a73032e263424882c90d2e1a4434c8a81150629fc0a381b914f23d6c53b8a75074a125453d842f071512563fa89f9037229d453b8441009218c424f8581050214320fac62703e91136167838b81e2090a0cbc19708ea196434b86930d12263c5488a950982182c5458a8d01e20b3c1e1842f092204d412186eb0dda1c9c35b838b0825065e0cb849513322a4c1648477089a146c26085f2892b09ec5208545092a1d222a2c61319320c6c1938ddb08a20a442af854500ee193c289867c832f065c30f8a93089a130428d419788ee17440cb8a930592113428d85f38be6182c56680f104862af41d48aa28c1709ec1db81f7009218062c9873e832f124415f86130ce20c9c24485470c16132c0cb86190d22180230cca8b150e0bb4542460b857e184c338848904f6182c34c8495140e2abc0fb857b1d562b2a305c2bf0c2619c4244827b13f62a44543868d0af6) (ReplayFast.packedGroup 6 0x286a1aec6c70d9629721abc4770f750c5e08583f683bb07740c9844300060e4c146885f0aae158c2a38611213e121c0c1865d005a0ffc7ed845b08c60f2c074853f0a5e0bbc02384330eae28742f3876083bb064c18b84890ad219b40b483bd05f215bc0ae85f508ee15741a983c302aa2b7424a8ae103ba1fe21a9cae314462ccc5a683a921210c5e23b8193005a122c2ae831703a606142fa878b09521e543cb875f0dbe1dcc31a861b0e2e0d5c5a6858d06a50d5e1e18d0307c60bcc56f4353969a0a8c5a043178aba122c3eb82b685d3074c0a4425d883e1ac20c9c02d07fe09740cb802d03261a5c348847707c210bc18b85a1059218e41e782e917a50c5e01683e1085e064c34b86910f9a0c5c5e98193005a168431c83bd08ee0ffc03583a903ba0c4428d832304323ef218bc3170af5097601681930d2e1a4412e839b17a6168431c82c908ee10cc174c3af0715097601681930d221a5c59687cd06a60d745e94193805a0ffc1bd8193032f063451e82e90961064e01683e1085e00b431c837b04ba0ef42d0847707fe01ac0ee83110752065c19183570daa3ef408b81931cd10dee12e802d0d620e6c3e6835d8c720a5c1d4806a84bb00b412e86b2863f064c72d43178dbe1e5c0168477091610bc18b425d805a0c7c01685a108ee122c03583a504b90d5e03583ff0f1218e21a9c02d08ee122c3e6857b0dbe1e5c18b831f886618e218bc4a9075e18e214bc3bd05c642420f2c6c101e20aa42748273044a078a0efc6df062d00b601684cb083a1fd40dc814703be079414b84a7085e0c7c55a8b09103a292218fc42f063e1254508882115f90c7e18a8a01147e03c421b80a506aa101401e43158d8213a4375820f0dbe1b4214bc2c908ee0a5c1c586fb058f1b041398eaf206e2ad44068a48852f0b240fc83a507522bbc7578b7883f311dc1c541e588ee0ffc0f2842f0cfa1de43378821151507963c5844c83bf00b40dc814708ee1fd420e84cb0916077c0f281f90dca12a20fcc42f139626044d0882f132107963cb86df20621b6406d86cf1395077e01681470372132c23b848b0f16157425487970dbe1922043c43303c900b601680870d2e077c0f9870508ee07e424586c1206e1e5439786ed0d6e1bbc38482ad09520a5c4078abc852f0b241d48353154628e426080a501e2083c5ca87eb044f0e3418f41f987fe10cc83e84c106a5077e15684770e0a26644ed848b138e10cc1d484a90f3a1af44074087805a07cc04381de81171e543cb90370dbe0dcc38b408788ee07cc382835d09160a5c5448b55115228845988ec905a6067c32c80f10d821bac37786ed0dbe1aac38486b70e7a0894113808b010e2b842608b4d07860c7c1ee831509ba0d5c29d81f8852f0a5c1d48a85143a0dcc05286ef0e1212ea14bc477058e2cec32c8296858f122c219825c852f11dc5428a1d1d920b4c0cf83730dd61134355855d044a130456e41f3877a0dec1e741df805a1c144d8898f135a25f40cf89bb057611dc245843307520c4425487950ef626ec32c848b059a1c841128781098226cc1e1831f04ca1042016c477005a07cc0ef81e985b207a20f9c02d08ee122c14b84c1058e1a5c16484850d8207cc37784330d722e2c5c08aa315ee0d5421b80a5080a0e62163c47709160ffc3c5844d08661d843ab8b3b150a0d5432c80a506e603c4375803d08021c9a14bc02d08ee077e1ff81df0d2e0b2483e81f3890a0e2a0efc02d0f1611d2016c02d05b2254437281df03d31bd40d7884683bf11dc24583ff052e1e8a016c47707fe00b422184c10f020acc37281f30d2e274c4cc89db138e0b1c11284330622077c6cf8db506160c8428e81e883e700b42608781056611dc4d789bb131e26c44d68659044a0b340efc3a5091610cc0ef83110ebe1c8415181f30ca500b623b848b07fe1e8c34b90550e52276c25487950f2e1e643af877b0eb61dcc3a9802c8f4711dc24589af137626cc4d8842f07860e941aa83dd21b10a5e34b89d320aa0a5a3c0c99d0d2e26a23b6c7350d2e274c4c4882f13311cd64d789bb136644b44be4689885e013a317c6970889162e32c85fb0ed9162659c869316750f961f28b750f522a4a1f2c6590d123a2c54a41e589160ea418881e504850dae1d4863886a728e457b881d154508063178c64809f11cc100402d933227844e9881b138e0f0c179836b06aa0a8c1888413082244341f183e506a600b41cc85890b16032402784e30bd2028425c44759d8e122c2ae825c888b160c400835b088a11d439a444589160ffc59d83110e6a111420987810de63c623cfcaeb0d262ba23a1c74316b91e4e29485b88f130c8c2cf467796ba1b1c574435b86b619da3a8cb5d085e2d9234ec3bd06f50dc61b88b8b076a2fb2242c7510f5505261608a410ad605240c28ddb0bca08c466a852f0d390dee24280990ada0e6c842846306f51bee40483a50df50f561ea876e8efb034c2fa839e8ef32d3c2178b4c8eef0b441668a948ec32cc42198b4e8eaf2cbc2198b428dcb1b941d783a513811d3e81b87b68e9b432c0cc474b87be01021c8c2f3072104862b685bf05c60264769405d8886197c24f83c908ae03d407b812100b9167e219859e8e9316c41ef4205859e08120f7c2b303dd0e76249839c86cf126c1b345f18f4e1e4a25dc2cd0be1)) (q (ReplayFast.packedGroup 6 0x1bac37786ed0dbe1aac39386b90e3a340c7db81a30196194c59a80d90626001c2c885ed04ea0a0a03fc2b501d1000e03f8003012e1a6434684770f7e2cf421983b50899025e03f80030d4e025c102861f000601fc3df815d07fe2dcc3a8874305ae07d2102c55115d1025e001807f0d4e025c2b9861108861f1c3df82050493086427442058d4e121c23b8b7316720b5c21986c101e2189c37584150dbe0f0426f8fb683bb179c5f74097800601fc3df809702bb1a4416482a71805025e7578742811719dc59c407f82ba025c34c807f0116000c0c9879f15c20efc2a98adf103e28320aec0970d3211dc045800309160ffc0ee83bf0aa61dfc0ae8249095219bc3bc881f0cf9077634c84770d26122c1ff84070b06415c1d684a90f2a40dc78c409780fe022c001809703260a344d383bf0aa608120c9c2d9031a28f43d0840909fe214a04bc07f01160b64001848b07fe07741df85530326081464c83270c261e8413d8451012e44e20eec003017210bc0ee428d87d22ba20eec003080e11dc16780f1048607741b8408788ee12aa03fc08b08ee000c245807f0d32021c1df85530efe057412484a908661b0437586df0abd05764d789b1103e25f2043c07f0d32000c2c183ad080e1a4c23b83ff0d3e0b3c12184330b1101fe0458477045e000c24583ff010e0efc2a9815d00fe3abc146415d8aa60efc308885f0886151c15f82c10c46122c1ff86c1086e0572160c553077e19ac84e42bf930e27642f389d0851b11dc24583ff00fe29642ff8bba817319cc34b8c00810f000c20382cf01e21b0437686b701721a5c5f68087174d02e605c8b3881d308340744227829a089413a81ee83d709d429040e9829a067c32c82cd044a09d437f86671a71022e074800301161a6434881eb15b20a3411342a7885e11dc3488eaf01e2154412185290be10a36001861f0ae615443e3820f09d21efa113c1eb0006022c348869917de2b642458c03085e1efc1b9804f0dd62f4436f85291a061542102cb030bfe285a0fcc125142d07ae074800303d6121c0e385730c22217c1c9844300620a1c872868308b63f6a0f5c08b0d3203a4001848b07fe11dc11381f906da05a403f81eb16062c3c3448b1683d73abc5ec8bbb09d209cc11280a5037a07ac102407f93be13e44e889a70f7a01fa113c997092a3abc56141f98f1e11dc0fc80bf051a089c1638b0e844f0dcc37586ed0dbe1adc1538a17162e03c41078113085e089c12142a79a06207452c428d855a1e3c4ef85451066269a0fcc78f09160ffc0c9828d03f22c3c5278823176107e624583730dda1adc153842f009e07e452280f1041e089c08942a794b220845dd428d858e0dcc37586df1a060c5452c419388ee13e44e887bd0ec61e92045c1930d1a022c00180e9152a1efc130cb57060e0ec43a081690f8d022e0c980e9000611dc0458487038e15cc308885f0726110c0348031050e0a9c872868308b60fdc06981ed9d5604a2045c47707fe07b4045842f0ef20984545830702d219f2045c47709160a3405f82bf075a022c25442bf969a3abc570428d8efe1132130c3ff085e19bc3bc83b1151507b6245850d136610bc25487970dbe192405f836d00d1064e0018a9101d2122c1ff82cd13721b0407886eb0dda1adc0ae8b730cb6189c2158b5d0c3e15cc5748e8b1451057681b87950dd61b7c23b815d0efe2d1c254857b0ea215cc514415d838e02fc5ae8d0315d103a6001815d086603a40c98699174d064e0ae843300061622074c15d0866000c074415d8006101c36090370e5e03c41678477048605740f68699055a064a0f6c00308b1013613a804c83bb000c3174193901e2b5a0aec0030d2e101c078844481d31a4c34b8b38817310cc222402b804200aa026c2d303d9011e0b28204805b3b347598034805717842f280158b26202a001c02d0326000c00a86911482187c5238477091609ec130855d0c4600ac02383a109521e543cb877b0dbe11b418884110786288c1ab8b40808f09ec7a5855d08ee122c1ff878b0fce12a43cb86df009a11b2015c55f0dba40dc36089ac802b0c9c2b185471482184c30f8a4708ee0afc24583ff005609ec13080470742005432b842d09521e5c36f903101a6176c12a822b0a7e3a1c0cc4047808e10cc023827b1e96122c1ff87e701722ed41d4804d8b3e045c31f804c81730ebc1ab84a914ba0e44529404794762e0c2f38b8c80572904523861f09162d845a58a2d085e0d5c59e4003832600ac42f85630c22183484f848703ba1a4401683ff0886000c05c85d91fb634641e582710a7e05741628047086628ec7a28b82817300b40158193090e427c42f86110ac60e4c2218003051a155c32e83ff1fb6116c23183cb01d228cc29785e280570774348802d06f60ba41de83a1005a064c0ee869108ee122c1ae84a91bb60b040c2856b05c21e5c2fa86050dbe0e2c815808503b2076c0d580130a5e177428e816100f600d4015811905ba02e2174c02d0326077434882e9091215a42b7866d0c0a0dec2fa838b06b20ea4589852517b90d6623b848b09521e5c36f902b010a0e141ac80130a5e17921c5cb970a4a2be2174c02d0326077434882e906f710cc2178b9685d30ba4245835d06f60ebc3c3437b97060e945c6435d88ee12a43cb86df2062180c1ae8b0706ae) (ReplayFast.packedGroup 6 0xac40a88f9d02b60b2c0048565005a2cbc17e8b3282a3451c3c5815105621b1c17e8b2e82a30ac41178b6116822d341a9865b044a0b44046814d0af6179c36e8721036e0304747412587aa103a043c003009e00bc17c8b4303a6289404682b1000e2da432d847704fa2d3c17e83a506aa2d642b880e501c21f0c250402f800e01ac017807d800e01f2017c0070d66013c00187fd00d60e948a38441056611dc04387cd03521684167812507c200bc0a5812f82a2156c2b380b1025e193430380630d46054c14380c10009054e05d8232825f14bc09780130e8a0a4413f4151809e06a41aa83a5000e075c0ec8639050e021428386dd0dc61b7c81b875f0eba1e5c09b876f095202741968235041100be00380030ffa11040279147044a1acc03583a504ea0acc04387cd0b4204941f0835508ee08bc0a480d3028e151c2ad80b102a217d405a823d0d6a1c3c38a8b75206e1d7466284e106d203ac04e82f103a200ba0a8c2e70c9a176403041478792001c02781a900d60e94220814719ea0e7c1fa84fd0c0e335476b845100c60a1c004904d0c52109a0a4ccf11f6d051e0ec80c100c1049600380cb8d8e18e2043c275044a02340a682fd07c215ec37186e10eba1c4c3b7872304760bc43be407d845e0e6c3e6836b052d013e03e8007009e1a4434b80cb010e125456d84b3030a08941398dad158d021e001806f00fa032c0278007024a09741598086824b110409240878b42203c3979037010d032e0278691000e000c03787f3019612544d5880f0e9e1cba065c007009e1a4403e86970196282c56d84b3044a09cc0a681ef158d032e003807d009e1a4406587cd131612cc109823f14b9032e003804f0d2201f4001806f088229b416280cb0966083c13c85190e5e40dc40b89e306e62f72065c20f019605940a682ef19f600ca065c81707c1013e03e8441000601bc02780cb024b06142b581831bb6181422984510e0206ac00984290a5e18ec2ee40cb800e000c03780cb092a2bb44ce8a0d15c20076106801c8197000c037807d009e032c28485f508820b8c2598125028e2a2a092c1251446051e112827519b904961de814d00c2129c35440cb800e000c03780cb092a2bb44ce8adf05f62b82077c43506ad032e03e804f0966032c4fd82271515032e03e8007009e12cc3bb80cb145a25f4416815d14460acc32d82250dba041c0b282750e321c8407780ed03de337413581a3034a054c0a885f90c4a12e2065c0070eee067c15881c5169608340f5404f800601bc003825d01960acc8a385a100d6000c037839b1d8e001c359825d044a1da43bb83a506aa02940de804f06e60bec2c086eb0dde1bc45ba86df0eb61ae432c86390a0e0e64142832d010a0cec0f381f1221a151c2ee81d903fe3b2c71240cb800e1da4001806f04ba1ddc3e685a107ca1bac043c37300d501f6001806f00fa0ef4003802905c6427c1cd80870d221e445678b2114ca0b545fc408780062b945128b4f029a133c030407d8006001c014806f00fa1a443c88b21178e27ac3428a650ae605245fc83a10d8e2e7a03ec00700062da45468b430fda26d2014c4170789001e00380032282107438284d112a200a434b8a63178a2e740f4907106ad00a60018b6716862d3c03e8a24800f000c0378007092a021c3fa81b90052284c57f8b0b1042268a043c00300de001c24a8781010e0b4c024858101961a5c58880a506e606f43778b050e1207cc27a8a188197012431b84770b0218c424f8441092a124457080a5039a0dcc56f86ef03e61c2425d8a0c810f2b9434b8b1e800f000c00387f50372051c23b8029019612bc268812503be1b7437190370eba06ec5558a03156e2afc043808d08360f6c3b741bb86e606ea0efcd030a0e29540468bb683772eb42648a4a824b12bc4e689930992260a065c06f136a140c04bd0b1056d00a61db820b05220a1c3a380291ba21aba003c0070d2e025c24f86310092082c2c08291050e0a4c1618637019607cc0dd812514122b141128273029a07ba092c12514a204b45ed412586e61bac36f8d03024a296a0ddc9e113122664096c27303be340a065c69708ee1104001806f025a06ec24881f501962ac456283a50502134a0fac44117b6106c2fa864d0b6a21220ddc9e10e52276c24686c7138d04b634b82b30eda06ec5588a09158a2af411282730bce04b40df84668377032c5d984c914a1032e1b981bd0dd635445de4097800e1a5c159800313d22b3434b800310222f8a003c2b30006001c024820b0b020b0c31b809703e6032c0dd8a9316aa1b245af41bb8cb207d4545871713f6089406d85fb0dba1b8437387210e261f7412081bb094507d60fa8a21169a089426b41f586e61bac36f836102bb340c51140cb8566263c4dd897d0d76196426c40978006001c024863704160b0c2c087710c62127c220847700de025c065815d039a2a1c3648b4082bb05745aa41cd874a06f414086dd0e2d057631b820b05860a4c1438631093e11045a68107217603ac138842503ee19541e685310c41032e3b889b3135e26c41d286c71359025e39a80cb012e2a2c549912d13f5032e5a48b3f0cb21ab204bc1bd16aa0734510400788ee0acc4da8b670e5a2a341698659000e2d0c0f98a250dfa140a003c659151a0b4c45b8225169e140c0528355037a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a44f78c0904f220f200cc0030cb23a4c24082ad088633843458b27181627c45f5849709d210dc1aa8831044a03c4360870321421bac37786ed01aa036436f87110e4e1ae438e829b0806102c134808902c605cc0b3823d0a7a17d41cb804f0742006471840cb9eda432c7d0402d844a1c643aa802d081a09a2047c08f0535021e0018086817f000c64640b98006022c345884c816310ec36240a781f2068405388150686402a053c34f189902860018e89144d026e0018ae716da0ad411286b4812f156c2ec86cc8117000c6f340879ab227c2041c2571a3609a203ec00308f60f0c216858b166e0d7c0a2406f833e1712035c00317d5008601080130a62177a034c6090d490176139802280b31674048852d0ca1013e159822f029633d47cd8148807b195432b84fd00ed00de3189086805f01242c983b7093e14c41728574805b09d421c4029855209e40b74023855232ca00cc0b7014d001e18083fd0c0e1862001c007005200b400c86990d22000c01185510a520c9c27d8bd10a8e07743e340238052008c00180190d221a6401680070f7e2fbc0178c0308be01a40698ad9070e40c2017c491006e2ea2011c02d088200a401184870c22217c1e48fda8047006434c8691000e000c5e88bef091a0ecc60186c71751000e00c8699005a00a40038003228201240378581004612544d38b0f037a2c0c0b481f8804700a401680230092082c143809b0a26147431884410b8630e2011c029005a082c143839300321a6400391410f1e01242c08441005e03ac011810717762b0c0de8bd880470e4c4e889d913be1ef424686c7138900660038023005200642dc802d0f2613ec3e3803d0e81008e00c802d0052001c001914100de2ba4570820b050e0e4c5718471133a1244024858122821254318849f088207341d88adf02d2283200cc007003200a40278477045e00b48a387bf00b201a43a1805d1a061a3436f8b570f2e0eb401140698ade184442f839308be0c0c1448287051603843e18747046501760038019228e08bc1ad808a80b305a43e3805916e62a443d685d080b31a3413085ce809f00640038029009e15cc3a1874108e608bc1d991471a061b7c3cb8023804612a2027c00700321d0401487c7007b451c2bd86df0f2e1b8c3ae86e7011a11cc1d984a9009e2d4c01e85e709861d0a027c4730d1a15340888b56807b2dcc5a9865b0249008e045868d207d0066016820b050e18c40148049088200bc00c809b0a26170a00cc02d0052110401780f701ea03ac105828707260b0c8a0822f000e000c01e80190efe013c02c80231682041c4d74059931e041c5454023888200bc075820b050e0e4c16182930c62127c011810702462d32011c77101d6110402485810c62127c11787fb136219244d983550dba1b8411280db0d8e1d7c1f88397013a0164050830f21fa108404183c108a615f406780f300461374280831c809f26e40838b5c807b110401780eb04160a1c1c982c322821dc40348097026900be10582910e8e0a1c318804901c601443078670805b00a400380030a8600bc0168699163a01bc19380bf0636151c3b3880514c100be00180070a8600a40168699005e1d9c0b48a61077e2b2c0e3812d17e900be0178acb0aa62f8453082c50bce0894139854708ce217c0df81ef17e900be0178a610ae6279c5f086c917e900be4f3882117c100b600180070a8600a40168169144a0efc5468b6504222d3c2c28113136900b6003800316ca150c01487670ac22a342a98b4f103e2892014c00700061e6c0149141005a01bc14686990f3d00b601780070f36000c0149141005a1a6434b8ad70552017405c81411a0500be003879b000600a48a0802d0d321a5c56b84070092160415285ba805b00b4003879b000600a48a085bd080e01743398d030dba40dc1b98582805b001c3cd8003005245042de8407009216042dd81bd0b0500a622786990d2e3032003c007009e00b4348802905f2074c017803d096611a458c86fb15f22c4c21a848d06b900f60178007009e00a417c81d3005a1a440018b21178e299419385470fe100be027802903a60be40168691000e00bc259803d028612d45298a5d14760e94363403d977e2ed45c1848d006f0ea4363402f800e013c01482f903a600b43488003178e050c53240298006001c014802d0d2e1a44027844100d60b14246802f165a311413d87490b421a8423b80630c720f5c1d48243095203ac3ca8797206e1b7c09b9031013a034c103811d00f2109a017c00700d601f4003804f005a000c014806b0d2e1a445e981430f9a00bc1f085a107920d541d285b304e60894154822f0882021c0a58cf50292034c0a3839f07ea156c05880b500a200dc075830f03a2027401e4087800e013c0168003005201ac34b869117a6050c3e681a9005e0f842d085b3091a0b14220812e805f00b4003806b0d2e1a445e983a5091a032a016c04f000e000c016802f03a60be404384b308d22b8c5768adf141a123c0778adc810f09f457282ed168500be00380030ffa00b412e8c4508ee013c220827b0e92451c2d086a107c201ac16780630c7210d41d484a90f2a40dc09b809d040e432c0d683e10c7210d43598f4b05e6403c1ca9002805b013c01781d305f2001c04384b3228e1e2c0168a230d8e2872016c441045e) (ReplayFast.packedGroup 6 0x4104093867b08de11f4042862304820e040c6844300320f2422e863a80b702a40aa849d01f20ab41648cc501d6016c36081fe80b716041de844100b6188c059867b07061f8c0428d3480b70ef40e7805106fe0e042e9811280370bc4119828304b60a9c39b86df0e62006c02d80a9017e0b2415d807080b7160415387370dce1f7437087130dba1f7c81b82bb09060ef40a9849d05ae331433d8623052a17941c185130a6202f439c805b0bea0994304806303e109960db87230399016e31181e50e6e1b8438983bd00b61944086844104aa0cac191808280b709c4325827b00b6073412482650b8d0a562a385d30cd217d432781190c99006e17882330506096c39b86dd206e0ef400d82bf052a0b0631681ba857f0bc4119828304b60a9c00d87370dba40dc1de868b052a18b409ec6c103f1006e05482f104660a0c12d82a7077a120c15d87370dba1b7c37390370e621f7415f82950bc2151c33485f507a2006c16480bf00e3086409e401b81260cbc1de815309c2331404e80eb040e031400d8071187206ea15fc2f104660a0c12d82a70e6e1b7481b82be817302a405c42bf83e21a2c035837302810a9e1de8705054e020c13d82b1056f0adc2cb8294856318ac15842b7877a00aa158c6090f4208ac3278287097d0a9e1de8441093e012431883b70c760f34015425b8cb202a43cd81df036a0aec39b82c90dba1b7c3838731054a4504024816f0b02067c107851904b61c82152c7370dba40dc152428385461cdc36e86df206e1cc414182a58d820812141c2bb03be02a43cd9141101e05ba119c0a90b561a543cd87370dba40dc3608211228207c60b38373034106ee360821082bb07c41ff80a902b607ac04087370dba1b7c3bd87310152056c34a808703d2130412e81f507860bc4179843103e60a8c38281bb02ba0a0c28c831109260354131841083e302a40ad823303d61a540f4815b010e18dc305825d08ca07c2151c0990ada0ef41c140c7871e0c82001c003018d066e001819a8153000c054429780063a4a146c00312fd0a260018956850b000c502428380062652140c00315a509fe0018c1284fb000c5e5427580062eba135c0030d3509860018bf284bb000c4ee424980062d6a121c003158109060018bfc847f000c5ff423d8006297a11ac003173108ce00189e4844f000c5e0421180062d8a102c003180d07fe0018c0883f3000c60541f58006270a0f9c003139d07c600189a483d7000c4db41e9800627b20f3c003168907960018b3683bf000c5b541dd800622220ebc0031429074e0018b00839b000c57341c780062c8a0e2c003164906fe0018b26837b000c53441bb800626120dcc003149906de0018a26836b000c53341b18006295a0d6c00317d106960018be68347000c5eb41a180062d420c2c0031559060e0018ac882df000c568416980062ae20b3c003151d057e0018bfa82bb000c4eb415b800627ba0aac0031745054e0018b6e82a3000c4f8414780062f320a1c003182d05060018ad4826f000c5d0413380062e92097c003170d04b60018b7c824b000c579412380062a7a08ec0031469044e05e80a6820f06a46b6904681f3000c5b640f78cc2198c00940f382ca3de2071c2871d69035e0018c17164e11945ff40d589260f0c21883110825020e0018081136e02a45b6865915ce0acc5b18a8f05a6020c513819f0e05020e0018a8f16c626dc5a88083000602941cd8b4506aa209459b408396d6000c2c280a506e61bbc35c839d166d0076001808101522db45b78687000602045b18b6b003a000c0548b6d0906020a03ec3c30bf6036c216807d07cd020e0018b6f151e26dc5a8839b168a0d543b28b36803b020400189b7151e289c5b7801d16a1020600180a9004600b45928c0907de27ba016c695004500a607890370e32020a011c0030152013c0118c09182627bc00182c901522c940458dcd044a03c436086230dda04cc38e897f04d1008e001804f0046301c4f680031646000c24b82c90cb203c423281e5086e42845fd8ad10c46034c22182d9213a1a0404885228047196402780230006269458d8b0d00521b0437586df0102254434e802c8103000c50a857b16021c1439f80ef039100a60018b0d16362c540148a1512a20e6c016c73f1602209c579402980060f0c24b86c10de21bcc2078b010e0a1cfc05280d68047000c02782c5055e196401489e517be09cc112802d17820d543428a5f12a22b245cc837307461bac81b83670d561cbc0f38022805b000c382839b159200cc52f40298006013c16282af0cb2038c0148497005a06c44a88273044a03c40f286c10e06428454f8ab90dde1bb406a80d907460d5435c871d0cea0a8c13480810a7a059a016c003055e196411281e509d210dc0da862302662812014c003058a120c32c89d709260d54342898512a22654139821300520594016872e81c7000c157865901c603cc11281e509d206d45568951148503ce00182af0cb21c141cd822503ca13a40da8a0481df000c67040e38006273c382839b132a00cc4c2404f800602a4027800300321a2c5938c0b17fe0f0c2fd815508622e9200cc0030152006402740cf800602a4592839b05c6057c5344019800602a43cd800300321a2c5938c0b13e22f341cd824914d5006600180a90032013e5928c170006)) (q (ReplayFast.packedGroup 6 0x9ba02ec1cf03c9016e15782b9036d0106054802d00b601740ad81ad04f603e413b80cb037a0af4090827d07be0104038824102aa027c08783a31fc202147ef84311da6001404b81fe819709ec07c8277058a08647a280ff04fa07fc04983bd045211047d1832f1f4a05541a68e36813f10b4220844303fe0574120405d81f2056c14082ad101e03ec397405b815200b406581ff038a089407c808b058a016c02e8163013e09f434281bd01b2211405184c7099a0394120801b8036033a072c1ef02e6205a067c4cd098e11040678101087903660d480bb018214e40718202819f0f2431686070e49028e42280630d45027e2c781ed08820714162839b019e0ef40de810b027e09041e4800680bb0714045844102b6163c0a181ad03c20894162809f0c46017413480eb00a230e418790cb0cf2028c1cd82e3037a086426d40a38b1e050c24c82c504fa12041aa8685037a028c7db86dd0ebe04dc1cb40a38352034c06d8241079231bc1fa86070c2a018c826828708c101760e28441035a163c0a1849902b60b1438d871f0e3a1b7c37887331a0602c409a805d04820274075821900a230e40de90cb0736081c07285950b32034c05a8c6e813f06b40a1849903da071411282a9058a0a2475b871b0e3e1c7436f86ab0de21f9439980b1026a19ec02e80a3013e03b42c38219037a069c1cd84e501b2039202dc0f901160a0409881bd00b6056a098c281038a0e6c0d6827d06aa04c40a1858d02b60d9c09bc3a302a904c622080f90c6e00bc31882410b5a1932065c0a901f20ffc040402b8f4200aa016c0cb015200b413d81df0f364504040411b844a34e4391819d00521c3a070cf330235032e0f4816f02b2077c1578811034900b60ef82c5005a071c06581c103d2064c0af9141040a03c435f86ed0d6e069406a81368197077c0ac80e102de0abc13b882b02ca203c8838f3d1d7e219406587311f563e9c71b86df067a3bac14d40e183d200b40e3815903be070432f800305b208640da809511b206a43e19069040616743d0914100be307c152402d83be09cc112822f02b20abc32c81c1005a07a4232815f08ae03ac8a0816f0262078c07041c181521e6a0ddc1d11e65053e0a781c103760724735421786223f02104c1c50a96071a0f6c65b0cb2050a05fc0bf036d073e34581328393070419a8e7a8383053c0dd834b066639b20ddc34f069a17ca0a7c14f10060d4419d9016836707ac054869502b506c60d0869503590636162816705a607aa0aec3c302b9061e05c869504ee03fa0aec31104710566054827e827f09cc11281ef08fa06cc28f805c825303e410b828080af015c8798e3e80af015c1a3833b1f61049e6c881271f7e0d447e0412786760cf47e84113815206f2000c29d0002093a03ec44300fa0922079c0f302cd03fe15682c511ba056a073c1590c2e043418286508173081434a81fe81671ba4414405582ca059a00cc22b04f60f6200bc0a902ba006400b80b30172039c02a80cd84fa1a2c0a3405585e20ab4164853309021b7437086e7206e1c4c07f86590d1604fc09982f305ea08fc0c68081037e0ffc21d806b016204d423f809f00aa033426e85a50bee0f1a07fd03701520a24038814302aa02040e2865b093a138466282f305ea0ffc02a81ad06aa027c2d280ed0eaa13742f583c681cf163c89d808106c60b24054840901ce09f4420822681cf0b24038884101cd02e6059801701fe120c39b86dd206e02e40c2837304e902e639b86e70fba1b7c39886dd206e1a2c15682f10172044c0c6813305e608fa089c4c10c161b04073c23505e6098205cc68b059202e404084410c6e00bc3188049041600dc3268295050e0a4c13882df0432335407340b981721dac0a040ff815209f414085330dba03ee81b80fa80e30bc4054818d00e103ee1b981ac81cf06c4179811c8167005c05480b30dd61b7c072c7370a6609f2059c0a90f36005c16482f101660634040845701d604d424d81ad0d2a0692059c0a90f3602cc34a82a5228203860b78373034902ce13e807184820bcc0aa4017815203e40f38483002e092417981e4802f02a407c87370dce1f7436e903705760bc40388505191219a40db81df0a8e005c0708153073e138430a8607013a02cc0f840e183e206a42cd80ff01f9005e085810d01ca038400b86150c0e07c43e180b38352018c10485e10182038a00bd0e30ca2195c1608515002e004c0e081f080e302a407c87370dba40dc17885f500e21e6c1cf810b03ee06ea038c5f5015203e439b86e30eba1b7481b82f10cce07c40d0839f0216042408680e700e2195c02185d9030d01c61aa810901ca03843e180c5010a0dbc1d181e48037042c21e401982ba0bc4054801b01f20ab400c827f0f3601c414081ad015216141b986eb0dbe04a4223836707560552038c0a901f20ab48a080708033006c17882a3054e006202dc1c90359006605480f90592050c0aa801900b6188c07d80b303fe0204078818d1026090207dc3bd0bc1016e05480f9055a016c038c1ff01020634120847d03d9016e05482a3037a0ef407c82ad0882016c36e903709c2331404e80eb1872432c0d6820706e60a0202dd041024e11bc23e808504820e0436d80fb039d00660548143093a0a8c0de83bd01f20ab4164858100b61bac37886df0fd2) (ReplayFast.packedGroup 6 0x36c78e87831d9e040c77480c902323c6c01390611d1e014c83f851107a60fb41f58f411e5608dc0ee81d301ba022436b40e9825a03a478f412d8f0a3ba4325863f1e36098c79640f7893603dc1e180f1023a0c9412b4129833e0ce489181fc808f089402341118cae195408885e2824f0974121883704c1049613b81a0824706340f3818503e620dc113411f847e1a2c124408d811a153c1b7411381c641a2088c5ef0271027e1498287013d01361a3804c820b0d2402640ff8686013207dc34d009903de218804c81e70cec02640e9866e0132070c3350099037e199804c81b70cc402640d5865a013205cc351009902d61a7804c814f0d2c026409b8566052204cd1390c390006147800080db0af43da405785b2211a008c0f700210116278804480ab013402b907f024d012619f804c805f4504017403781ce00ca017c06d0c6e00cc22080550c620edc1cd802f0092082c01b864d050e0a4c0708cd50ace1754186802481230e8c026407183e207aa036c055088229b4077806d00ce01c4142873f029a0854220863100660edc01780e10c9a1554628407180da1104536863100660edc01786550c9a03842aa84f680db02a402a80f902ce06dc0e6805b01d1015613d805480cf0864109828480ab082c14382910092311431880550c9e00cc1db860080ab144c12880130b2600ce001802c8053018472781891f450096053804c801b0bdc125817c800716ac054802901f200940db854b00b619643cd800303660b3c019800d05b20eec13d8745039a02840ce821b039500a62d580a90f36000c0248029004a00cc13886950226087407f4029815202e41084025801a16ac054879b00060b641dd818e801b16ac054879b00060124019827b0105000e01985ab01521e6c00680252282082c1438293000609ec0ab84ee800716ac054879b004a4504001873b001a160401984f3005203e41468281022634547bc819f055609ec3698208805316ac054879b004a450400684f300061cec105869500ce03ca012c0250102009401985ab01520034320864b0c8e1e6c07c81cd005213cc7ce87d1036d00a60e68225015203e40f582cf042209c404182d9035200a4340870f08b611442e383170491009613d8032801b00cc13d80250b5602a43cd800d00e21a541089141183601540364071801a16ac01280a90f3607fc8a08c1b051a01b67bb852b0099003601283ff00e202041ff80a901f207ac0e682490cb2125c07882b508f617ec1e1800d03ce32243e9875506aa0682006c0a901f211ec0e685fb00da089401980910a8e17042a58efb036e003412590a88123073413884a30fb21c4c2e3406d8b5602a407c803304e21e6c2e58fd91dfe026c0bc810500da0644712407187fe110c038864d0c4602040f58ceb039901c62d580a90f36024404140258b5602a43cd80030b3a16ac054879b00060eec10f85c9043606dc0d48025039a01c412480b501f20ad48a0821105b207ac2e6803304e2110c16780f1044a1934014862300ee1c3c13680fb0e3e1bc412b809d193a2a7477a81891c1d01c62d580a90f36450410882d903d603e4019827109461f4c16782250051019e34a854b0a9206dc0f3809901c5016619e804c8067019c019869500b206dc2d5821b0a9602a40388055220e3de42798c73031501c603380330d2a01640db85ab0436152c054879b228206841088071009a42d41888fc280e300cc34a85ab01521e6c8a082110342019c02c81b704360d14279804d0fce14ac10b40678b5600cc34a81eb01521e6c024821101e20b3c02c81b70436152c02d865900ce059c26281a080cf06dc16c83bb0e8a112484e819d05320a2c0d7807700ce073405081ca80cf324430b80df18fe019c77e405980661a542d580a90f3601c40b382d9077606a43a285ab00661a54054879b00e2059c8a08211004a07340d0804d064614ac18880d50492110c02c40d5809a17ec06d8431028a17247df8fc10c8a3f1a038c1e10b56000c01986950b5606842c281eb014a0784054879b00aa21940fd870b0de20ce412b8263042218c460d8f7c806716ac054879b01f200cc06a8025050204a4038818681ab035408980a90222056a06ac5ab01521e6c07c9141017200cc0c98241035a056c045c0f10d821bb435b80d5009900ce2d580a9038a1e6c07c80812282012410581f7006e0a04094808b0a260a1c2fa8d3d00660d04089814b0b450476188804c822306b41d88280821f053c0264035806a0132083cf9f01970bcc0264071983620aa026c04d03c901762ad85930bc1013602680a900e20552026c04d0152055406582350c160172065c0a902aa0abc06586eb206e1b7c3978107101e048a083c0a902aa01743828951025a15ec08e404d824a07d413c8107046a20f40268437026615dc091410781520554157805d2282048c408812e81f7052c27f8f9b047503b633280e78b560102072c06102e63e02065c6c103e901b603681711eb24274893409fa1de038a04bc27b01cd01c634a802c804b025432f82d911b21f0c0d4820306360ee415e811f20d2041c04281630b0200b40d88071004a1a540f54071805a03e410f9141030d00960168483004a1a540f340258cb2126c0168549074e0d540128111205e1a542db87592282088c3af871904220b3c1cb80f10816))) (q (q (ReplayFast.packedGroup 6 0x108a001c049095a000c17b80fb1c61005e79e87c11d7e043a008c197023d00061de80e7015200041d08011017e008c345801e8023004400e80168047051c029835500d5007e0d081e706aa014a00ec0bb01fa06bc37a80108003030405d801f000200742cd8112803f02ec060801f0baa0004008911101322a9c0b580090812027a00bc4c1002d007e06c801d8002004c00bc02f0105004e2608010800b0b3c14b81ea800302a41de83a10182030c02a8013000a00f4000827b07be1d2c00b803e8003432c37b816b02da0b6c79e8009061200d408681190bba000415e829f003e316412281d4800b030400986f7057a015406180bb01520ef42d581a901b2044c23c84610082432c2a384830576001408681030232094c2fa86690fa640dc221844100b2021c345813c8027015406180bb01820ef4028801301b2432c0024013802602a41de83a1007a16ac02280408027015406180c1077a015c06c801d074200f42d580410026012c011804d03321be400484ea809b0f2421f810b020215e431e83f8804707642ec80228097012c256802389ee0132009c023095a07642ec85670ab61f2429380cf0025008e21f80350bb21cac0ec8043019e008a02bc055018602ec06083bd2196110c0028c1b0039001608980050bb212b401a40558182030c2ea85d700aa0af437b8ed303b608c40d5805f04f6066202ac3bd018217540ec84ad00a202348658f210a3a036400484bd0b5101460548441009e06840f380f902a60734108849900f900f60b381530342079c0e181ea802f005c06580cc802f005c12040238a5e175c00986c308c6115438683fa802f1a2c11f4015837e1a2c0e6401181ce19940178011004600541de803d00ba005c21686a100a2015403380570b3606bc2ac4055885a015200bc02f01ce19940088015077a0174011803d1e96016c00b827700b307ac10881a100ca04740788f06802f00bc0738665002200541de805d004600f47a5801704220684032811d1fb9005e00b802f01ce19940088015077a0174011803d1e9602ec086867f00b2019c7d0405d864242d4846864280b7040c00b405980b6047411e826103060164113405b834606e40b4827500b3083c0834017804600f400a83bd1e9600bc02880171e1e016416e80558186015202cc0c30111005e02c80171fc1016616e8fb5002f030c5ea8016802b008c0088059007a0ac42f085e50b2e005202cc03d00460044158802b056e091c00880e700b600bc02882c500ce048c09380cb1f663e7c048812480a300bc02c8050807b09ec011402b80ae150427640238022039c01785ab00460aec32c808303d6092410881cd036e028407782d90bf60b3c08d4011805e2544041827b012e00ac02e80c1007a1e84008403d857a0a4407180a7049e156c2ec803c80bb017403b811100d21942015c02f12a2020c04b82bd021a00ac00c805d06ca1a8a015c0c1005501460f58249042206840288166805700bc4a88083005609ec1d0842d01ce0aec09182bd031a120c086801900220a4407182530a8e17d433487d30fb21f6c81b87750eba01c409380cb0895004637b829f057a080400880731845029e37b82bd0526038c0ea855b0bb20934175408d8bae030c01a40039c4a009c62881751c6e192c0018e3e811339447f080db1fd501260248fb51f9603fc71f40658492032c0f3406180ce059c10681b6805704ac0154059815203e40f381a106aa25440db809100a712042bd90290119014605280f680570a8c2df8201077a00ac67a4005800a0a1c834404d8d160502022c68b01ad00c63138152800700c48468031004e000c02290cb1c4a3d9c703864104ce3922022c51720f2002486b90cb009a05dc7b740038062000c7b386410792014432383f707e600cc1de80448007014c02c80fb0006191c617804080b300c418c82f680a700c428b805900920df4029404980c203ec0248e3880c338f40268fb280b3145c41c403180c2019407980d51c7200c402c406580c203cc02c80d51c7213c4013813b1c86139c32086471c92391c202850f0bd2088472285370cf212da030c0591c7619040268fb100c200c61bc817f0bb220e40598573006101867e4804d1f6213c4013813b1f86139c3238fc70bd2199c1108fc50a1614dc33c85af09aa1fbc135405980b238f40798fbc80b3037c07d8e3a80a70964062402780b23c6c0298e13004e3c8c0c08f0b01e6032202cc0531c26009c79180b91e4a190401380651dd21e3479680531c263c8c05c8f25009a3c7427880591e3e145c07d8061044220e432385351e523c9c79580c701da142c29b84e30cce17a433c8971096d016602980591c2501960328f2500a6384c0138f2301e63d9c78f406580a6384c01380b91e45014e0138f2300ca3c7c06f805280cb014c0138f23014e0e247924059804e03cc7914027804e3c940748f1d00b2018407080b51e3e384c221844100c901660138f2501ba3c7c02c808881bb33f40748f1d01ba0dd41bb85fd08320c2c013811718a103a60138f25020a022206ec089004e3c9402c81051e3e3c74221844105fd03268658f1e804f009c044c1171c25014e0618060804f03a4030812d1e3e036c78e9061004e0de40ec8f270f0604643228f1b1d9e3cac12a823703ae02a41de8208804f04b478f80e900c2) (ReplayFast.packedGroup 4 0x2a4345806b02820294004819b042609dc432827b002a01fc02380bf03f20e6c2208c1b0005002608a8ebf0651001e0f58007042203c4002800907a61afc0f58007042203c40188005006e1bb438e8011039a03bc2d34009800e092410881eb01160682003c03702a6001c01980010882068400481e7001609ec006806501223d2c7ef81e7000201240328091063d00360f3803b001a01940488fb3032a05ec8048eed1f11003600681e68017002c124400d807601940488fde801300dc0a98007049200cc0d0800900170734077846a80130004220827b045231141e7800901260cbc005874d021d002e298852f00ea018c1508020801306dc0f5806102ce005c09480a504be01ba003c009006616c41cd8001039a08941e48441090603bc2bf80a1004e018404d80d3000d00260d081e70d0e00b400083df00120424048844101de002c0858028801733d4021802480130f7c0f383c90882068400f8615001211441fa800b00f60c22005c3c9088211441fa800101de33d400590cb01220bda005c001021e024432380288013068400086150046181c220801d0122003417b817d001600242aa8039014602ba011c441022a01ec0778161003a02440728fa2803f00040f38441034231bc1fc8451095a024400e8633094a0bda00ec3c90c52)) (q (ReplayFast.packedGroup 3 0xc004868b04ee002c00682df043202fc0518845098e133400780c5010a0a6c36e90370d8207e4622801b01ad003e01b80070d1601ac01980a900060abc002827700020024005800d05be086405f8121028e0d5442280a30352120c21d81ed013a02b405580b10dd61b7c3ea87270a660f040698011001e025402780cf01ad0046241822d01a203ac07a810100da0202006c72f0e6240dc36f808f0161002e00380a9006609dc0018001022a01ec03c8109022e02f405b81bb001602fc10c8fa31f4a037c7d0400b8352028c64d82870032027a004c0070152021a001c037000e000c3458150800700cc0008007006e) (ReplayFast.packedGroup 1 0xcc0008003000e004c0024007800200bc00140058106000600080070d1e0012003c0010056001601b80a9000a001c15780330002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29589 : (runProg 6 (evenMask 217) (s29589,get4 s29589 0) p29589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h27 h64 h72 h76 h80 h88 h100 h103 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u84 := (R u20 Z989 20)
  have u91 := (R u27 Z1360 27)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29589 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4212 u79 79) u96 96),Z7733,(R u1 Z3 1)⟩,⟨Z1193,Z5424,Z1193,Z1193⟩,⟨Z2191,Z5848,Z2191,Z2191⟩,⟨(R Z2970 u60 60),Z6755,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z4435,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1476 29),Z5519,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6072,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3260 u128 128),Z6866,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4600,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1755,(R Z5620 u112 112),Z1755,Z1755⟩,⟨Z2575,Z6358,Z2575,Z2575⟩,⟨Z3528,(R Z7341 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u20 Z997 20),(R Z5215 u79 79),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1972,(R Z5759 u100 100),Z1972,Z1972⟩,⟨Z2787,Z6538,Z2787,Z2787⟩,⟨Z3724,Z7580,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4248 u79 79),Z7810,(R u65 Z34 65)⟩,⟨(R Z1225 u8 8),(R (R Z5456 u96 96) u103 103),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2236,Z5956,Z2236,Z2236⟩,⟨Z2997,Z6801,Z2997,Z2997⟩⟩,⟨⟨Z316,(R (R Z4516 u96 96) u100 100),Z316,Z316⟩,⟨(R u93 Z1497 93),(R Z5547 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2440,(R Z6122 u88 88),Z2440,Z2440⟩,⟨Z3317,Z6989,Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4642 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5642,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2615 113),Z6416,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3589,(R Z7504 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u29 Z1050 29),(R Z5240 u79 79),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2030,(R (R Z5779 u100 100) u112 112),Z2030,Z2030⟩,⟨(R Z2834 u103 103),Z6576,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3767,(R Z7634 u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4340 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1332,Z5475,Z1332,Z1332⟩,⟨(R u124 (R u76 Z2278 76) 124),Z5994,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨(R u124 Z3087 124),(R Z6823 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4534 u96 96) u112 112),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1535 93),(R Z5567 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),Z6182,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3352,Z7093,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4676 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1830,(R Z5718 u96 96),Z1830,Z1830⟩,⟨(R u113 Z2714 113),(R Z6454 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3637,Z7523,Z3637,Z3637⟩⟩,⟨⟨Z1111,(R (R (R Z5269 u79 79) u100 100) u103 103),Z1111,Z1111⟩,⟨Z2083,(R Z5802 u112 112),Z2083,Z2083⟩,⟨(R u64 Z2851 64),Z6614,(R u64 Z2851 64),(R u64 Z2851 64)⟩,⟨Z3843,(R Z7654 u88 88),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4392 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1369 27),Z5495,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u109 Z2321 109),Z6030,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6843,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4559 u100 100) u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5600 u96 96) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6246 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3454,Z7249,Z3454,Z3454⟩⟩,⟨⟨(R Z933 u84 84),(R Z4707 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1936,(R Z5737 u96 96),Z1936,Z1936⟩,⟨Z2770,(R Z6486 u88 88),Z2770,Z2770⟩,⟨Z3682,Z7547,Z3682,Z3682⟩⟩,⟨⟨Z1148,(R Z5296 u79 79),Z1148,Z1148⟩,⟨Z2156,(R Z5824 u103 103),Z2156,Z2156⟩,⟨(R (R Z2890 u88 88) u128 128),Z6660,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,⟨Z3881,Z7690,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4220 u79 79),Z7742,(R u65 Z19 65)⟩,⟨(R Z1198 u88 88),Z5429,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2199,(R Z5855 u112 112),Z2199,Z2199⟩,⟨(R u124 Z2976 124),Z6768,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u14 Z256 14),(R Z4449 u112 112),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1485 93),(R (R Z5534 u96 96) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z6082,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3267 64),Z6887,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4608,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1761 u100 100),(R Z5625 u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2579 49),Z6374,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3540,Z7390,Z3540,Z3540⟩⟩,⟨⟨(R u20 Z1001 20),(R Z5220 u79 79),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1976,(R (R Z5764 u100 100) u103 103),Z1976,Z1976⟩,⟨Z2803,Z6546,Z2803,Z2803⟩,⟨Z3735,Z7589,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4316,Z7835,(R u1 Z38 1)⟩,⟨(R u93 Z1286 93),(R Z5460 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2240,Z5964,Z2240,Z2240⟩,⟨(R Z3020 u60 60),Z6808,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4521 u96 96) u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1501 29),Z5552,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2457 u16 16),Z6132,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3321,Z7029,Z3321,Z3321⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4651,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R Z1817 u103 103),Z5648,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,Z6426,Z2628,Z2628⟩,⟨Z3595,(R Z7508 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5245 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2035,(R Z5785 u100 100),Z2035,Z2035⟩,⟨(R Z2839 u103 103),Z6584,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3795,(R Z7638 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z87,(R Z4351 u112 112),Z87,Z87⟩,⟨Z1347,(R Z5481 u103 103),Z1347,Z1347⟩,⟨(R u45 Z2300 45),Z6002,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3094 124),(R Z6827 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4539 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1556 29),(R Z5572 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),Z6200,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3373,(R Z7111 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4687,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1834,(R Z5723 u96 96),Z1834,Z1834⟩,⟨Z2748,(R Z6462 u88 88),Z2748,Z2748⟩,⟨Z3644,Z7528,Z3644,Z3644⟩⟩,⟨⟨Z1118,(R (R Z5277 u79 79) u103 103),Z1118,Z1118⟩,⟨(R u109 Z2110 109),(R Z5807 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2855 64),Z6622,(R u64 Z2855 64),(R u64 Z2855 64)⟩,⟨Z3854,(R Z7658 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4402 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1381 27),(R Z5501 u112 112),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u109 Z2325 109),Z6046,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3183,Z6848,Z3183,Z3183⟩⟩,⟨⟨(R Z510 u78 78),(R Z4564 u100 100),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5604 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6260,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3460,(R Z7308 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z981,Z4716,Z981,Z981⟩,⟨Z1945,(R Z5742 u96 96),Z1945,Z1945⟩,⟨Z2774,Z6498,Z2774,Z2774⟩,⟨Z3690,Z7555,Z3690,Z3690⟩⟩,⟨⟨Z1154,(R Z5301 u79 79),Z1154,Z1154⟩,⟨Z2161,(R (R Z5830 u103 103) u112 112),Z2161,Z2161⟩,⟨(R u49 Z2895 49),Z6668,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3885,Z7697,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4235 u79 79) u112 112),Z7751,(R u65 Z23 65)⟩,⟨Z1205,Z5436,Z1205,Z1205⟩,⟨Z2210,Z5862,Z2210,Z2210⟩,⟨(R u124 Z2984 124),Z6793,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u72 Z276 72),Z4455,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1489 93),(R Z5538 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6090,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3274 64),Z6948,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4623 u103 103),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1770,(R Z5630 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2591 49),Z6394,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3564,Z7493,Z3564,Z3564⟩⟩,⟨⟨(R u20 Z1005 20),(R Z5228 u79 79),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1987,(R (R Z5769 u100 100) u112 112),Z1987,Z1987⟩,⟨Z2810,Z6554,Z2810,Z2810⟩,⟨Z3741,Z7605,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4327 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1316,(R (R Z5465 u100 100) u103 103),Z1316,Z1316⟩,⟨Z2244,Z5978,Z2244,Z2244⟩,⟨(R u124 Z3031 124),Z6812,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4526 u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1505 29),Z5557,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),Z6140,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3326,(R Z7083 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4659,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1822,(R (R (R Z5709 u96 96) u100 100) u103 103),Z1822,Z1822⟩,⟨(R u124 Z2665 124),Z6434,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3615,Z7513,Z3615,Z3615⟩⟩,⟨⟨Z1095,(R (R (R Z5260 u79 79) u96 96) u103 103),Z1095,Z1095⟩,⟨Z2042,(R Z5792 u103 103),Z2042,Z2042⟩,⟨Z2843,Z6596,Z2843,Z2843⟩,⟨Z3813,(R Z7643 u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4366,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1355,(R Z5486 u103 103),Z1355,Z1355⟩,⟨(R u109 Z2313 109),Z6010,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6832,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z455,(R Z4548 u96 96),Z455,Z455⟩,⟨(R u29 (R u27 Z1566 27) 29),(R Z5577 u112 112),(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R u113 Z2517 113),Z6210,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3385,Z7204,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z897 20),(R Z4694 u112 112),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1838,(R (R (R Z5727 u96 96) u103 103) u112 112),Z1838,Z1838⟩,⟨Z2756,(R Z6470 u88 88),Z2756,Z2756⟩,⟨Z3651,Z7534,Z3651,Z3651⟩⟩,⟨⟨Z1128,(R Z5281 u79 79),Z1128,Z1128⟩,⟨(R u109 Z2128 109),Z5813,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2860 64),Z6634,(R u64 Z2860 64),(R u64 Z2860 64)⟩,⟨Z3868,(R Z7667 u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4414,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1413,Z5508,Z1413,Z1413⟩,⟨(R u45 Z2330 45),(R Z6056 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3207 u128 128),Z6852,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4572 u100 100) u112 112),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1712,(R (R Z5609 u100 100) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6270,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,Z7312,Z3465,Z3465⟩⟩,⟨⟨(R Z988 u91 91),Z4729,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1949,(R Z5748 u96 96),Z1949,Z1949⟩,⟨Z2778,Z6510,Z2778,Z2778⟩,⟨Z3707,(R Z7569 u88 88),Z3707,Z3707⟩⟩,⟨⟨Z1161,(R (R Z5306 u79 79) u112 112),Z1161,Z1161⟩,⟨Z2177,(R Z5837 u103 103),Z2177,Z2177⟩,⟨(R u113 Z2933 113),Z6690,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z4194 u79 79),Z7702,(R Z4194 u79 79),(R Z4194 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4240 u79 79),Z7776,(R u65 Z29 65)⟩,⟨(R u20 Z1212 20),Z5441,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2217,Z5871,Z2217,Z2217⟩,⟨(R u124 Z2988 124),Z6797,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u72 Z289 72),Z4467,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1493 93),(R (R Z5543 u100 100) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2396 45),Z6114,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3284 64),(R Z6959 u88 88),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R (R Z4631 u103 103) u112 112),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1787,Z5637,Z1787,Z1787⟩,⟨(R u113 Z2605 113),Z6406,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3572,Z7499,Z3572,Z3572⟩⟩,⟨⟨(R u20 Z1009 20),(R Z5233 u79 79),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1999,(R (R Z5774 u100 100) u112 112),Z1999,Z1999⟩,⟨Z2820,Z6570,Z2820,Z2820⟩,⟨Z3761,Z7614,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4333,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1327,(R Z5471 u100 100),Z1327,Z1327⟩,⟨(R (R Z2267 u12 12) u60 60),Z5986,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3051 u91 91),(R Z6819 u88 88),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4530 u96 96),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1509 29),(R (R Z5561 u103 103) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),Z6152,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,Z7087,Z3335,Z3335⟩⟩,⟨⟨(R Z750 u13 13),Z4671,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1826,(R (R Z5713 u96 96) u100 100),Z1826,Z1826⟩,⟨(R u49 Z2687 49),Z6442,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3620,Z7517,Z3620,Z3620⟩⟩,⟨⟨Z1101,(R (R Z5264 u79 79) u96 96),Z1101,Z1101⟩,⟨(R Z2055 u8 8),(R Z5797 u112 112),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2847,Z6606,Z2847,Z2847⟩,⟨Z3821,(R Z7647 u88 88),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4379 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1359,Z5490,Z1359,Z1359⟩,⟨(R u109 Z2317 109),Z6018,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6839,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4553 u100 100),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1594 93),Z5583,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,Z6218,Z2522,Z2522⟩,⟨Z3422,Z7210,Z3422,Z3422⟩⟩,⟨⟨Z927,(R Z4702 u112 112),Z927,Z927⟩,⟨(R u109 Z1905 109),(R Z5732 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2763,(R Z6478 u88 88),Z2763,Z2763⟩,⟨Z3671,Z7542,Z3671,Z3671⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z5288 u79 79) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2145,(R Z5819 u103 103),Z2145,Z2145⟩,⟨Z2878,Z6648,Z2878,Z2878⟩,⟨Z3876,(R Z7675 u88 88),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z4426 u96 96),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u20 Z1424 20),Z5514,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2334 45),Z6064,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3216 64),Z6857,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z564 u79 79) u91 91),(R Z4588 u100 100),(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,⟨Z1734,(R Z5616 u100 100),Z1734,Z1734⟩,⟨(R u113 Z2555 113),Z6350,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3496,(R Z7332 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u20 Z993 20),(R Z5208 u79 79),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1962,(R Z5754 u100 100),Z1962,Z1962⟩,⟨Z2783,Z6526,Z2783,Z2783⟩,⟨Z3715,(R Z7573 u88 88),Z3715,Z3715⟩⟩,⟨⟨Z1170,Z5418,Z1170,Z1170⟩,⟨Z2186,Z5842,Z2186,Z2186⟩,⟨Z2956,(R Z6719 u88 88),Z2956,Z2956⟩,⟨(R Z4203 u79 79),Z7713,(R Z4203 u79 79),(R Z4203 u79 79)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4214 u79 79) u100 100),Z7734,(R u1 Z8 1)⟩,⟨(R Z1195 u88 88),Z5425,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2192,Z5849,Z2192,Z2192⟩,⟨(R Z2972 u60 60),Z6756,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z244,(R Z4439 u103 103),Z244,Z244⟩,⟨(R u29 Z1477 29),Z5520,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6074,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3261 u128 128),Z6867,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),(R Z4602 u112 112),(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨Z1756,Z5621,Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z6362,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3531,Z7343,Z3531,Z3531⟩⟩,⟨⟨(R u20 Z998 20),(R Z5216 u79 79),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1973,(R Z5760 u100 100),Z1973,Z1973⟩,⟨Z2795,Z6540,Z2795,Z2795⟩,⟨Z3726,Z7581,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z35,(R Z4250 u79 79),Z7818,Z35⟩,⟨Z1254,(R Z5457 u96 96),Z1254,Z1254⟩,⟨Z2237,Z5958,Z2237,Z2237⟩,⟨Z2999,Z6803,Z2999,Z2999⟩⟩,⟨⟨Z318,(R Z4518 u96 96),Z318,Z318⟩,⟨(R u93 Z1498 93),(R Z5549 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u64 Z2443 64),(R Z6124 u88 88),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3318,Z6992,Z3318,Z3318⟩⟩,⟨⟨(R u14 Z688 14),(R Z4643 u103 103),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5643 u112 112),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2616 113),Z6418,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3591,(R Z7505 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u29 Z1056 29),(R Z5241 u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2031,(R (R Z5781 u100 100) u112 112),Z2031,Z2031⟩,⟨(R Z2836 u103 103),Z6578,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3773,(R Z7635 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4344,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1335,(R Z5476 u112 112),Z1335,Z1335⟩,⟨(R u124 (R u76 Z2284 76) 124),Z5996,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨(R u124 Z3088 124),(R Z6824 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4535 u96 96) u112 112),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1553,Z5568,Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z6184,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3353,(R Z7095 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4678,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1831,(R Z5719 u96 96),Z1831,Z1831⟩,⟨(R u113 Z2719 113),(R Z6456 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3639,Z7524,Z3639,Z3639⟩⟩,⟨⟨Z1114,(R (R (R Z5272 u79 79) u100 100) u112 112),Z1114,Z1114⟩,⟨(R u45 Z2084 45),Z5803,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2852,Z6616,Z2852,Z2852⟩,⟨Z3847,(R Z7655 u88 88),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4395,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1370 27),Z5497,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u109 Z2322 109),Z6032,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6844,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4560 u100 100) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5601 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6248 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3455,Z7257,Z3455,Z3455⟩⟩,⟨⟨Z936,(R Z4708 u112 112),Z936,Z936⟩,⟨Z1937,(R (R Z5738 u96 96) u112 112),Z1937,Z1937⟩,⟨Z2771,(R Z6488 u88 88),Z2771,Z2771⟩,⟨Z3684,Z7548,Z3684,Z3684⟩⟩,⟨⟨Z1149,(R Z5297 u79 79),Z1149,Z1149⟩,⟨Z2157,(R Z5826 u103 103),Z2157,Z2157⟩,⟨(R (R Z2891 u88 88) u128 128),Z6662,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,⟨Z3882,Z7691,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4224 u79 79) u103 103),Z7748,(R u65 Z20 65)⟩,⟨(R Z1199 u88 88),Z5430,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2203,(R Z5856 u112 112),Z2203,Z2203⟩,⟨Z2978,Z6769,Z2978,Z2978⟩⟩,⟨⟨(R u14 Z264 14),(R Z4450 u112 112),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1486 93),(R Z5535 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),Z6084,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3268 64),Z6918,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4618,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R Z1762 u100 100),(R Z5626 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2586 49),Z6378,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3542,(R Z7489 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u20 Z1002 20),(R Z5221 u79 79),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1978,(R (R Z5766 u100 100) u103 103),Z1978,Z1978⟩,⟨Z2806,Z6548,Z2806,Z2806⟩,⟨Z3737,Z7590,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4318,Z7844,(R u1 Z39 1)⟩,⟨(R u93 Z1287 93),(R Z5462 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2241,Z5966,Z2241,Z2241⟩,⟨(R u124 Z3026 124),Z6809,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4522 u96 96) u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1502 29),Z5553,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z6134,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3323,Z7039,Z3323,Z3323⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4652,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1819,Z5649,Z1819,Z1819⟩,⟨(R u20 Z2647 20),Z6428,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3596,(R Z7509 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5246 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2036,(R Z5788 u100 100),Z2036,Z2036⟩,⟨Z2840,Z6588,Z2840,Z2840⟩,⟨Z3799,(R Z7639 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z88,Z4354,Z88,Z88⟩,⟨Z1348,(R Z5482 u103 103),Z1348,Z1348⟩,⟨(R u45 Z2306 45),Z6004,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3098 124),Z6829,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4540 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1557 29),Z5573,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),Z6202,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3375,Z7154,Z3375,Z3375⟩⟩,⟨⟨Z883,Z4688,Z883,Z883⟩,⟨Z1835,(R Z5724 u96 96),Z1835,Z1835⟩,⟨Z2749,(R Z6464 u88 88),Z2749,Z2749⟩,⟨Z3645,Z7531,Z3645,Z3645⟩⟩,⟨⟨Z1119,(R Z5278 u79 79),Z1119,Z1119⟩,⟨(R u109 Z2115 109),(R Z5809 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2856,Z6624,Z2856,Z2856⟩,⟨Z3856,(R Z7660 u88 88),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4403 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1382 27),(R Z5502 u112 112),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 Z2326 109),Z6050,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3201,Z6849,Z3201,Z3201⟩⟩,⟨⟨Z512,(R Z4565 u100 100),Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5606 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),Z6262,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3462,Z7309,Z3462,Z3462⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z4718,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1946,(R (R Z5743 u96 96) u112 112),Z1946,Z1946⟩,⟨Z2775,Z6500,Z2775,Z2775⟩,⟨Z3691,Z7559,Z3691,Z3691⟩⟩,⟨⟨Z1155,(R Z5302 u79 79),Z1155,Z1155⟩,⟨Z2164,(R (R Z5831 u103 103) u112 112),Z2164,Z2164⟩,⟨(R u49 Z2901 49),Z6674,(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3886,Z7698,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4236 u79 79) u112 112),Z7761,(R u65 Z26 65)⟩,⟨(R u20 Z1206 20),Z5437,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2211,(R Z5864 u112 112),Z2211,Z2211⟩,⟨(R u124 Z2985 124),(R Z6794 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u72 Z277 72),Z4462,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1490 93),(R Z5540 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2393 45),Z6092,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3278 64),Z6950,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4624 u103 103),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1772,(R Z5631 u103 103),Z1772,Z1772⟩,⟨(R u113 Z2602 113),(R Z6402 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3566,Z7494,Z3566,Z3566⟩⟩,⟨⟨(R u20 Z1006 20),(R Z5229 u79 79),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1990,(R Z5770 u100 100),Z1990,Z1990⟩,⟨Z2815,Z6556,Z2815,Z2815⟩,⟨Z3756,Z7606,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4328 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1321,(R Z5467 u100 100),Z1321,Z1321⟩,⟨Z2247,Z5980,Z2247,Z2247⟩,⟨(R u124 Z3033 124),Z6813,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4527 u96 96),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5558,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2496 49),Z6146,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3327,Z7084,Z3327,Z3327⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4660,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1823,(R (R Z5710 u96 96) u100 100),Z1823,Z1823⟩,⟨(R (R Z2677 u84 84) u100 100),Z6436,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3616,Z7514,Z3616,Z3616⟩⟩,⟨⟨Z1096,(R (R Z5261 u79 79) u96 96),Z1096,Z1096⟩,⟨Z2044,(R Z5794 u103 103),Z2044,Z2044⟩,⟨Z2844,Z6602,Z2844,Z2844⟩,⟨Z3816,(R Z7644 u88 88),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4367,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1356,(R Z5487 u103 103),Z1356,Z1356⟩,⟨(R u109 Z2314 109),Z6012,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3102 124),Z6833,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z459,(R Z4550 u96 96),Z459,Z459⟩,⟨(R u29 Z1567 29),(R Z5579 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z6212,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3405,Z7206,Z3405,Z3405⟩⟩,⟨⟨(R u20 Z898 20),(R Z4695 u112 112),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1840,(R (R Z5728 u96 96) u103 103),Z1840,Z1840⟩,⟨Z2757,(R Z6472 u88 88),Z2757,Z2757⟩,⟨Z3656,Z7535,Z3656,Z3656⟩⟩,⟨⟨Z1140,(R Z5283 u79 79),Z1140,Z1140⟩,⟨Z2136,Z5816,Z2136,Z2136⟩,⟨Z2867,Z6636,Z2867,Z2867⟩,⟨Z3873,(R Z7668 u88 88),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z139,Z4415,Z139,Z139⟩,⟨(R u27 Z1414 27),(R Z5510 u96 96),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2331 45),Z6058,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3208 u128 128),Z6853,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4576 u100 100),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1723,(R (R Z5612 u100 100) u112 112),Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z6272,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,Z7313,Z3467,Z3467⟩⟩,⟨⟨(R u20 Z990 20),Z4730,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1950,(R Z5749 u96 96),Z1950,Z1950⟩,⟨Z2780,Z6512,Z2780,Z2780⟩,⟨Z3708,(R Z7570 u88 88),Z3708,Z3708⟩⟩,⟨⟨Z1164,(R Z5308 u79 79),Z1164,Z1164⟩,⟨Z2183,(R Z5838 u112 112),Z2183,Z2183⟩,⟨Z2942,Z6692,Z2942,Z2942⟩,⟨(R Z4196 u79 79),Z7705,(R Z4196 u79 79),(R Z4196 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4245 u79 79),Z7777,(R u65 Z30 65)⟩,⟨(R u20 Z1214 20),Z5442,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2220,Z5875,Z2220,Z2220⟩,⟨Z2989,Z6798,Z2989,Z2989⟩⟩,⟨⟨(R Z298 u78 78),Z4468,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1494 93),(R Z5544 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2397 45),Z6115,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 (R Z3285 u60 60) 64),(R Z6972 u88 88),(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4632 u103 103) u112 112),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1788,(R Z5638 u112 112),Z1788,Z1788⟩,⟨(R u113 Z2612 113),Z6410,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3574,(R Z7501 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u20 Z1011 20),(R Z5234 u79 79),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z2001,(R Z5775 u100 100),Z2001,Z2001⟩,⟨Z2822,Z6572,Z2822,Z2822⟩,⟨Z3763,Z7615,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4334,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1328,(R Z5472 u100 100),Z1328,Z1328⟩,⟨(R (R Z2268 u12 12) u60 60),Z5988,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 Z3080 124),(R Z6820 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4531 u96 96),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5562 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2506 113),Z6154,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,Z7088,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4672,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,(R (R Z5715 u96 96) u100 100),Z1827,Z1827⟩,⟨(R u49 Z2693 49),(R Z6450 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3632,Z7519,Z3632,Z3632⟩⟩,⟨⟨Z1102,(R (R Z5266 u79 79) u96 96),Z1102,Z1102⟩,⟨(R Z2056 u8 8),Z5798,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u64 Z2848 64),Z6608,(R u64 Z2848 64),(R u64 Z2848 64)⟩,⟨Z3823,(R Z7649 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4383 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u27 Z1362 27),Z5492,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2318 109),Z6020,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6840,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4556 u100 100),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5586,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u49 Z2523 49),Z6228,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3427,(R Z7215 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R Z930 u84 84),(R Z4703 u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z1906 109),(R (R Z5733 u96 96) u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2764,(R Z6480 u88 88),Z2764,Z2764⟩,⟨Z3672,Z7543,Z3672,Z3672⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z5290 u79 79) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2150,(R Z5821 u103 103),Z2150,Z2150⟩,⟨(R Z2887 u128 128),Z6654,(R Z2887 u128 128),(R Z2887 u128 128)⟩,⟨Z3877,(R Z7680 u88 88),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R Z4427 u96 96),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u124 (R u76 Z1455 76) 124),Z5515,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u45 Z2335 45),Z6066,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3237,Z6863,Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4592 u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1735,(R Z5617 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6351,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3509,(R Z7337 u88 88),Z3509,Z3509⟩⟩,⟨⟨(R u20 Z994 20),(R Z5209 u79 79),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1963,(R Z5755 u100 100),Z1963,Z1963⟩,⟨Z2784,Z6534,Z2784,Z2784⟩,⟨Z3716,(R Z7575 u88 88),Z3716,Z3716⟩⟩,⟨⟨Z1171,(R Z5420 u96 96),Z1171,Z1171⟩,⟨Z2187,(R Z5843 u112 112),Z2187,Z2187⟩,⟨Z2965,(R Z6736 u88 88),Z2965,Z2965⟩,⟨(R (R Z4209 u79 79) u96 96),Z7715,(R (R Z4209 u79 79) u96 96),(R (R Z4209 u79 79) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4215 u79 79) u100 100),Z7735,(R u1 Z9 1)⟩,⟨(R Z1196 u88 88),(R Z5426 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2197,Z5852,Z2197,Z2197⟩,⟨(R u124 Z2973 124),Z6757,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z247,Z4447,Z247,Z247⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5532 u96 96) u100 100),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2360 109),Z6078,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3263,Z6875,Z3263,Z3263⟩⟩,⟨⟨(R u76 Z599 76),(R Z4603 u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1759 u100 100),Z5623,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2577 49),Z6366,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3533,Z7344,Z3533,Z3533⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z5217 u79 79) u112 112),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1974,(R (R Z5762 u100 100) u103 103),Z1974,Z1974⟩,⟨Z2797,Z6542,Z2797,Z2797⟩,⟨Z3729,Z7582,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4252 u79 79),Z7819,(R u1 Z36 1)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z5458 u96 96),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2238,Z5960,Z2238,Z2238⟩,⟨(R u27 Z3017 27),(R Z6806 u88 88),(R u27 Z3017 27),(R u27 Z3017 27)⟩⟩,⟨⟨Z320,(R Z4519 u96 96),Z320,Z320⟩,⟨(R u93 Z1499 93),(R Z5550 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2446,Z6126,Z2446,Z2446⟩,⟨Z3319,Z7016,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z689 14),(R Z4644 u103 103),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5645 u112 112),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2617 113),Z6420,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3593,(R Z7506 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5242 u79 79) u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2032,(R (R Z5782 u100 100) u112 112),Z2032,Z2032⟩,⟨(R Z2837 u103 103),Z6580,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3793,(R Z7636 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4348,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1342,Z5477,Z1342,Z1342⟩,⟨(R u45 Z2298 45),Z5998,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3092 124),(R Z6825 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4536 u96 96) u112 112),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 (R u27 Z1554 27) 29),Z5570,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u113 Z2511 113),(R Z6186 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3359,Z7100,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4679,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1832,(R (R Z5720 u96 96) u112 112),Z1832,Z1832⟩,⟨Z2731,(R Z6458 u88 88),Z2731,Z2731⟩,⟨Z3641,Z7525,Z3641,Z3641⟩⟩,⟨⟨Z1116,(R (R Z5273 u79 79) u100 100),Z1116,Z1116⟩,⟨(R u45 Z2090 45),Z5805,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2853,Z6618,Z2853,Z2853⟩,⟨Z3848,(R Z7656 u88 88),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4396,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1376 27),Z5498,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u109 Z2323 109),Z6034,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3158,Z6845,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z500 76),(R Z4561 u100 100),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5602 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z6256,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3456,Z7285,Z3456,Z3456⟩⟩,⟨⟨(R u27 (R u20 Z941 20) 27),Z4714,(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨Z1940,(R Z5739 u96 96),Z1940,Z1940⟩,⟨Z2772,Z6494,Z2772,Z2772⟩,⟨Z3688,Z7549,Z3688,Z3688⟩⟩,⟨⟨Z1151,(R (R Z5298 u79 79) u112 112),Z1151,Z1151⟩,⟨Z2158,(R Z5827 u103 103),Z2158,Z2158⟩,⟨(R (R Z2892 u88 88) u128 128),Z6664,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩,⟨Z3883,Z7692,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4227 u79 79),Z7749,(R u65 Z21 65)⟩,⟨(R u20 Z1202 20),(R Z5432 u96 96),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2205,Z5858,Z2205,Z2205⟩,⟨Z2979,Z6770,Z2979,Z2979⟩⟩,⟨⟨(R u14 Z267 14),(R Z4451 u112 112),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1487 93),(R Z5536 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2384 45),Z6086,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3272 64),Z6946,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4619,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨Z1763,(R (R Z5627 u103 103) u112 112),Z1763,Z1763⟩,⟨(R u49 Z2587 49),Z6382,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3551,Z7490,Z3551,Z3551⟩⟩,⟨⟨(R u20 Z1003 20),(R Z5222 u79 79),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1983,(R (R Z5767 u100 100) u103 103),Z1983,Z1983⟩,⟨Z2807,Z6550,Z2807,Z2807⟩,⟨Z3738,Z7592,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4325 u96 96),Z7846,(R u1 Z40 1)⟩,⟨(R u93 Z1299 93),(R Z5463 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,Z5968,Z2242,Z2242⟩,⟨(R u124 Z3028 124),Z6810,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4523 u96 96) u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5554 u112 112),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2491 49),Z6136,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3324,Z7054,Z3324,Z3324⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4655 u112 112),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1820,Z5652,Z1820,Z1820⟩,⟨(R Z2649 u60 60),Z6430,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3613,(R Z7510 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5258 u79 79) u96 96) u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2038,(R Z5790 u103 103),Z2038,Z2038⟩,⟨Z2841,Z6590,Z2841,Z2841⟩,⟨Z3810,(R Z7640 u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4355,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1353,(R (R Z5483 u103 103) u112 112),Z1353,Z1353⟩,⟨(R u45 Z2307 45),Z6006,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6830,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4546 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 (R u27 Z1564 27) 29),Z5575,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u113 Z2515 113),Z6204,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3378,Z7165,Z3378,Z3378⟩⟩,⟨⟨(R u20 Z894 20),Z4691,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1836,(R (R Z5725 u96 96) u103 103),Z1836,Z1836⟩,⟨Z2750,(R Z6466 u88 88),Z2750,Z2750⟩,⟨Z3647,Z7532,Z3647,Z3647⟩⟩,⟨⟨Z1120,(R Z5279 u79 79),Z1120,Z1120⟩,⟨(R u109 Z2121 109),(R Z5810 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2858 64),Z6630,(R u64 Z2858 64),(R u64 Z2858 64)⟩,⟨Z3861,(R Z7661 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4406,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u27 Z1383 27),Z5504,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2328 109),Z6052,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3205 u128 128),Z6850,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4567 u100 100),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5607 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6264,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3463,Z7310,Z3463,Z3463⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z4719,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1947,(R (R Z5745 u96 96) u112 112),Z1947,Z1947⟩,⟨Z2776,Z6502,Z2776,Z2776⟩,⟨Z3703,(R Z7567 u88 88),Z3703,Z3703⟩⟩,⟨⟨Z1158,(R (R Z5303 u79 79) u112 112),Z1158,Z1158⟩,⟨Z2173,(R Z5833 u103 103),Z2173,Z2173⟩,⟨(R u49 Z2907 49),Z6676,(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3887,Z7699,Z3887,Z3887⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4238 u79 79),Z7769,(R u65 Z27 65)⟩,⟨(R u20 Z1208 20),(R Z5438 u112 112),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2212,(R Z5865 u112 112),Z2212,Z2212⟩,⟨(R u124 Z2986 124),Z6795,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4463,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1491 93),(R Z5541 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2394 45),Z6096,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3279 64),Z6952,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4628 u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1774,(R Z5633 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2603 113),(R Z6403 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3568,Z7495,Z3568,Z3568⟩⟩,⟨⟨(R u20 Z1007 20),(R (R Z5230 u79 79) u112 112),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1996,(R Z5772 u100 100),Z1996,Z1996⟩,⟨Z2817,Z6560,Z2817,Z2817⟩,⟨Z3758,Z7612,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4330 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1322,(R (R Z5468 u100 100) u112 112),Z1322,Z1322⟩,⟨Z2253,(R Z5982 u88 88),Z2253,Z2253⟩,⟨Z3037,Z6815,Z3037,Z3037⟩⟩,⟨⟨(R u72 Z383 72),(R Z4528 u96 96),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1507 29),(R Z5559 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2498 49),Z6148,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3328,Z7085,Z3328,Z3328⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4667,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1824,(R (R Z5711 u96 96) u100 100),Z1824,Z1824⟩,⟨Z2681,Z6438,Z2681,Z2681⟩,⟨Z3618,Z7515,Z3618,Z3618⟩⟩,⟨⟨Z1098,(R (R Z5262 u79 79) u96 96),Z1098,Z1098⟩,⟨Z2047,(R Z5795 u103 103),Z2047,Z2047⟩,⟨(R u64 Z2845 64),Z6603,(R u64 Z2845 64),(R u64 Z2845 64)⟩,⟨Z3817,(R Z7645 u88 88),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4371,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1357,Z5488,Z1357,Z1357⟩,⟨(R u109 Z2315 109),Z6014,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6834,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4551 u96 96),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1568 29),(R Z5580 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6214,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3413,Z7207,Z3413,Z3413⟩⟩,⟨⟨Z908,(R Z4696 u112 112),Z908,Z908⟩,⟨(R u45 Z1873 45),(R (R Z5730 u96 96) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2760,(R Z6474 u88 88),Z2760,Z2760⟩,⟨Z3661,Z7539,Z3661,Z3661⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z5286 u79 79) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2138,(R Z5817 u103 103),Z2138,Z2138⟩,⟨Z2869,Z6640,Z2869,Z2869⟩,⟨Z3874,(R Z7669 u88 88),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z141,Z4416,Z141,Z141⟩,⟨(R u27 (R u20 Z1415 20) 27),Z5512,(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨(R u45 Z2332 45),Z6060,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3209,Z6854,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z542 76),(R Z4584 u100 100),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1725,(R Z5613 u100 100),Z1725,Z1725⟩,⟨(R u113 Z2553 113),Z6274,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,Z7314,Z3488,Z3488⟩⟩,⟨⟨(R u20 Z991 20),Z4731,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1951,(R Z5752 u96 96),Z1951,Z1951⟩,⟨Z2781,Z6514,Z2781,Z2781⟩,⟨Z3710,(R Z7571 u88 88),Z3710,Z3710⟩⟩,⟨⟨Z1167,(R Z5309 u79 79),Z1167,Z1167⟩,⟨Z2184,Z5839,Z2184,Z2184⟩,⟨Z2946,Z6704,Z2946,Z2946⟩,⟨(R Z4197 u79 79),Z7707,(R Z4197 u79 79),(R Z4197 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4246 u79 79),Z7789,(R u65 Z31 65)⟩,⟨Z1216,(R (R Z5454 u96 96) u100 100),Z1216,Z1216⟩,⟨Z2223,Z5919,Z2223,Z2223⟩,⟨Z2990,Z6799,Z2990,Z2990⟩⟩,⟨⟨Z300,(R (R Z4514 u96 96) u100 100),Z300,Z300⟩,⟨(R u93 Z1495 93),(R Z5545 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2398 45),Z6118,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 (R Z3286 u60 60) 64),(R Z6975 u88 88),(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4635 u103 103),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1789,Z5639,Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z6412,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3575,(R Z7502 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z1042,(R (R Z5236 u79 79) u96 96),Z1042,Z1042⟩,⟨Z2002,(R Z5777 u100 100),Z2002,Z2002⟩,⟨Z2828,Z6574,Z2828,Z2828⟩,⟨Z3764,Z7625,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4336,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1329,(R Z5473 u103 103),Z1329,Z1329⟩,⟨(R u124 Z2271 124),Z5990,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3082 124),(R Z6821 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4532 u96 96),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1531 93),(R Z5564 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z6156,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,Z7089,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4674 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,(R (R Z5716 u96 96) u100 100),Z1828,Z1828⟩,⟨(R u49 Z2694 49),(R Z6451 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3633,Z7520,Z3633,Z3633⟩⟩,⟨⟨Z1107,(R (R Z5267 u79 79) u96 96),Z1107,Z1107⟩,⟨(R u72 Z2072 72),Z5800,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u64 Z2849 64),Z6610,(R u64 Z2849 64),(R u64 Z2849 64)⟩,⟨Z3824,(R Z7652 u88 88),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4388,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u27 Z1366 27),Z5493,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u109 Z2319 109),Z6022,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6841,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4557 u100 100) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u64 Z1624 64),(R (R Z5598 u96 96) u100 100),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2524 49),Z6238,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R Z7227 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z931 u84 84),(R Z4704 u112 112),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1924,(R Z5734 u96 96),Z1924,Z1924⟩,⟨Z2768,(R Z6482 u88 88),Z2768,Z2768⟩,⟨Z3675,Z7544,Z3675,Z3675⟩⟩,⟨⟨Z1146,(R (R Z5293 u79 79) u112 112),Z1146,Z1146⟩,⟨Z2151,(R Z5822 u103 103),Z2151,Z2151⟩,⟨(R (R Z2888 u88 88) u128 128),Z6656,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,⟨Z3879,Z7688,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4428 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1470 29),(R Z5516 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6068,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3258 u128 128),Z6864,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u76 Z593 76),Z4595,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1736,Z5618,Z1736,Z1736⟩,⟨(R u113 Z2557 113),(R Z6354 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3521,(R Z7338 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z5211 u79 79) u96 96),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1969,(R (R Z5756 u100 100) u112 112),Z1969,Z1969⟩,⟨Z2785,Z6535,Z2785,Z2785⟩,⟨Z3718,(R Z7576 u88 88),Z3718,Z3718⟩⟩,⟨⟨Z1172,Z5422,Z1172,Z1172⟩,⟨Z2188,(R Z5845 u112 112),Z2188,Z2188⟩,⟨(R Z2967 u60 60),(R Z6752 u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩,⟨(R (R Z4210 u79 79) u96 96),Z7724,(R (R Z4210 u79 79) u96 96),(R (R Z4210 u79 79) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4218 u79 79),Z7741,(R u1 Z18 1)⟩,⟨(R Z1197 u88 88),Z5427,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2198,(R Z5853 u112 112),Z2198,Z2198⟩,⟨(R u124 Z2975 124),(R Z6767 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u14 Z255 14),Z4448,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1484 93),(R Z5533 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2361 109),Z6080,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3266 64),Z6876,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4604 u112 112),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1760 u100 100),Z5624,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2578 49),Z6368,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3536,Z7353,Z3536,Z3536⟩⟩,⟨⟨(R u20 Z1000 20),(R Z5218 u79 79),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1975,(R (R (R Z5763 u100 100) u103 103) u112 112),Z1975,Z1975⟩,⟨Z2801,Z6544,Z2801,Z2801⟩,⟨Z3733,Z7588,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4314,Z7825,(R u1 Z37 1)⟩,⟨(R u29 (R u27 Z1266 27) 29),(R (R Z5459 u96 96) u112 112),(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨Z2239,Z5962,Z2239,Z2239⟩,⟨(R u27 Z3018 27),Z6807,(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4520 u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1500,(R Z5551 u103 103),Z1500,Z1500⟩,⟨(R u64 Z2452 64),Z6130,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3320,Z7017,Z3320,Z3320⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4648 u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1815 u100 100),(R Z5646 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2626,Z6424,Z2626,Z2626⟩,⟨Z3594,(R Z7507 u88 88),Z3594,Z3594⟩⟩,⟨⟨Z1065,(R Z5243 u79 79),Z1065,Z1065⟩,⟨Z2033,(R Z5784 u100 100),Z2033,Z2033⟩,⟨(R Z2838 u103 103),Z6582,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3794,(R Z7637 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4350 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1344,Z5480,Z1344,Z1344⟩,⟨(R u45 Z2299 45),Z6000,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3093 124),(R Z6826 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z406,(R Z4538 u96 96),Z406,Z406⟩,⟨(R u29 Z1555 29),Z5571,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z6198,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3372,(R Z7107 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4680,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,(R Z5721 u96 96),Z1833,Z1833⟩,⟨Z2734,(R Z6460 u88 88),Z2734,Z2734⟩,⟨Z3642,Z7526,Z3642,Z3642⟩⟩,⟨⟨Z1117,(R (R Z5275 u79 79) u100 100),Z1117,Z1117⟩,⟨Z2107,Z5806,Z2107,Z2107⟩,⟨(R u64 Z2854 64),Z6620,(R u64 Z2854 64),(R u64 Z2854 64)⟩,⟨Z3852,(R Z7657 u88 88),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4401 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1380 27),(R Z5499 u112 112),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u109 Z2324 109),Z6036,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3169 64),Z6846,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4563 u100 100),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5603 u96 96) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z6258,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3458,Z7307,Z3458,Z3458⟩⟩,⟨⟨(R u27 (R u20 Z944 20) 27),Z4715,(R u27 (R u20 Z944 20) 27),(R u27 (R u20 Z944 20) 27)⟩,⟨Z1943,(R Z5741 u96 96),Z1943,Z1943⟩,⟨Z2773,Z6496,Z2773,Z2773⟩,⟨Z3689,Z7550,Z3689,Z3689⟩⟩,⟨⟨Z1152,(R Z5299 u79 79),Z1152,Z1152⟩,⟨Z2159,(R (R Z5828 u103 103) u112 112),Z2159,Z2159⟩,⟨Z2893,Z6666,Z2893,Z2893⟩,⟨Z3884,Z7694,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4234 u79 79) u112 112),Z7750,(R u65 Z22 65)⟩,⟨Z1203,Z5434,Z1203,Z1203⟩,⟨Z2209,Z5859,Z2209,Z2209⟩,⟨(R u124 Z2983 124),Z6773,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z270 u8 8),Z4454,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1488 93),(R (R Z5537 u96 96) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),Z6088,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3273 64),(R Z6947 u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u76 Z605 76),Z4620,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1765,(R Z5628 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6386,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3563,Z7492,Z3563,Z3563⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z5224 u79 79) u96 96),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1984,(R Z5768 u100 100),Z1984,Z1984⟩,⟨Z2809,Z6552,Z2809,Z2809⟩,⟨Z3739,Z7598,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4326 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,(R Z5464 u100 100),Z1307,Z1307⟩,⟨Z2243,Z5974,Z2243,Z2243⟩,⟨(R u124 Z3030 124),Z6811,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4524 u96 96) u103 103),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1504 29),Z5555,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2492 49),Z6138,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3325,Z7082,Z3325,Z3325⟩⟩,⟨⟨Z741,(R Z4656 u112 112),Z741,Z741⟩,⟨Z1821,(R (R Z5708 u96 96) u100 100),Z1821,Z1821⟩,⟨(R u124 Z2659 124),Z6432,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3614,Z7512,Z3614,Z3614⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5259 u79 79) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2041,(R (R Z5791 u103 103) u112 112),Z2041,Z2041⟩,⟨(R u64 Z2842 64),Z6592,(R u64 Z2842 64),(R u64 Z2842 64)⟩,⟨Z3811,(R Z7641 u88 88),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4356,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1354,(R Z5484 u103 103),Z1354,Z1354⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6008,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6831,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4547 u96 96),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u29 (R u27 Z1565 27) 29),Z5576,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u113 Z2516 113),Z6208,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3384,(R Z7203 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u20 Z895 20),Z4692,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1837,(R (R Z5726 u96 96) u103 103),Z1837,Z1837⟩,⟨Z2754,(R Z6468 u88 88),Z2754,Z2754⟩,⟨Z3649,Z7533,Z3649,Z3649⟩⟩,⟨⟨Z1121,(R (R Z5280 u79 79) u112 112),Z1121,Z1121⟩,⟨(R u109 Z2122 109),Z5812,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2859,Z6632,Z2859,Z2859⟩,⟨Z3866,(R Z7664 u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4407,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1386 27),Z5505,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨Z2329,(R Z6054 u88 88),Z2329,Z2329⟩,⟨(R Z3206 u128 128),Z6851,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u27 Z529 27),(R Z4568 u100 100),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5608 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z6268,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,Z7311,Z3464,Z3464⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z4720,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1948,(R (R Z5746 u96 96) u112 112),Z1948,Z1948⟩,⟨Z2777,Z6504,Z2777,Z2777⟩,⟨Z3706,(R Z7568 u88 88),Z3706,Z3706⟩⟩,⟨⟨Z1160,(R (R Z5305 u79 79) u112 112),Z1160,Z1160⟩,⟨Z2176,(R Z5834 u103 103),Z2176,Z2176⟩,⟨(R u113 Z2921 113),Z6678,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3888,Z7700,Z3888,Z3888⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4239 u79 79),Z7770,(R u65 Z28 65)⟩,⟨Z1210,Z5439,Z1210,Z1210⟩,⟨Z2215,(R Z5868 u112 112),Z2215,Z2215⟩,⟨(R u124 Z2987 124),Z6796,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u72 Z286 72),Z4466,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1492 93),(R Z5542 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),Z6108,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3280 64),Z6954,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R (R Z4630 u103 103) u112 112),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1786,Z5634,Z1786,Z1786⟩,⟨(R u113 Z2604 113),(R Z6404 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3569,Z7498,Z3569,Z3569⟩⟩,⟨⟨(R u20 Z1008 20),(R Z5231 u79 79),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1998,(R Z5773 u100 100),Z1998,Z1998⟩,⟨Z2818,Z6564,Z2818,Z2818⟩,⟨Z3759,Z7613,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4332 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1323,(R Z5469 u100 100),Z1323,Z1323⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5984 u88 88),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3042,(R Z6818 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4529 u96 96),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5560 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2500 49),Z6150,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3333,Z7086,Z3333,Z3333⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4668,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1825,(R (R (R Z5712 u96 96) u100 100) u112 112),Z1825,Z1825⟩,⟨(R u49 Z2682 49),Z6440,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3619,Z7516,Z3619,Z3619⟩⟩,⟨⟨Z1099,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1099,Z1099⟩,⟨(R Z2053 u8 8),Z5796,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2846,Z6604,Z2846,Z2846⟩,⟨Z3818,(R Z7646 u88 88),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4378 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1358,(R Z5489 u112 112),Z1358,Z1358⟩,⟨(R u109 Z2316 109),Z6016,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6836,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4552 u96 96),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1569 29),Z5582,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),Z6216,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,Z7208,Z3417,Z3417⟩⟩,⟨⟨Z926,(R Z4701 u112 112),Z926,Z926⟩,⟨Z1894,(R (R Z5731 u96 96) u103 103),Z1894,Z1894⟩,⟨Z2762,(R Z6476 u88 88),Z2762,Z2762⟩,⟨Z3670,Z7540,Z3670,Z3670⟩⟩,⟨⟨(R Z1143 u88 88),(R (R (R Z5287 u79 79) u103 103) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2140,(R (R Z5818 u103 103) u112 112),Z2140,Z2140⟩,⟨Z2872,Z6644,Z2872,Z2872⟩,⟨Z3875,(R Z7670 u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4418,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u27 (R u20 Z1418 20) 27),(R Z5513 u103 103),(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6062,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3211,Z6856,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z547 76),(R Z4587 u100 100),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1733,(R Z5615 u100 100),Z1733,Z1733⟩,⟨(R u113 Z2554 113),Z6280,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3491,(R Z7320 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u20 Z992 20),Z4732,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1961,(R (R Z5753 u100 100) u103 103),Z1961,Z1961⟩,⟨Z2782,Z6518,Z2782,Z2782⟩,⟨Z3713,(R Z7572 u88 88),Z3713,Z3713⟩⟩,⟨⟨Z1169,(R Z5312 u79 79),Z1169,Z1169⟩,⟨Z2185,Z5841,Z2185,Z2185⟩,⟨Z2953,Z6717,Z2953,Z2953⟩,⟨(R Z4199 u79 79),Z7709,(R Z4199 u79 79),(R Z4199 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4247 u79 79),Z7797,(R u65 Z32 65)⟩,⟨(R u20 Z1219 20),(R Z5455 u96 96),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2224,Z5954,Z2224,Z2224⟩,⟨Z2991,Z6800,Z2991,Z2991⟩⟩,⟨⟨Z315,(R (R Z4515 u96 96) u100 100),Z315,Z315⟩,⟨(R u93 Z1496 93),(R (R Z5546 u100 100) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),Z6120,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 (R Z3290 u60 60) 64),(R Z6979 u88 88),(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4636 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1791,Z5641,Z1791,Z1791⟩,⟨(R u113 Z2614 113),Z6414,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3578,(R Z7503 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5238 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2003,(R Z5778 u100 100),Z2003,Z2003⟩,⟨Z2831,Z6575,Z2831,Z2831⟩,⟨Z3765,(R Z7633 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4338 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1330,Z5474,Z1330,Z1330⟩,⟨(R u76 Z2272 76),Z5992,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u124 Z3086 124),(R Z6822 u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4533 u96 96) u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1533 93),Z5566,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z6164,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,Z7091,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4675 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1829,(R (R Z5717 u96 96) u103 103),Z1829,Z1829⟩,⟨(R u113 Z2708 113),(R Z6452 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3635,Z7522,Z3635,Z3635⟩⟩,⟨⟨Z1108,(R (R Z5268 u79 79) u100 100),Z1108,Z1108⟩,⟨(R (R (R Z2077 u100 100) u103 103) u112 112),Z5801,(R (R (R Z2077 u100 100) u103 103) u112 112),(R (R (R Z2077 u100 100) u103 103) u112 112)⟩,⟨Z2850,Z6612,Z2850,Z2850⟩,⟨Z3830,(R Z7653 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4390 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1368 27),(R Z5494 u112 112),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 Z2320 109),Z6024,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6842,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4558 u100 100) u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1627 u16 16),(R Z5599 u96 96),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2525 49),Z6244,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3452,Z7248,Z3452,Z3452⟩⟩,⟨⟨(R Z932 u84 84),(R Z4706 u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1934,(R Z5736 u96 96),Z1934,Z1934⟩,⟨Z2769,(R Z6484 u88 88),Z2769,Z2769⟩,⟨Z3680,Z7546,Z3680,Z3680⟩⟩,⟨⟨(R Z1147 u88 88),(R Z5294 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2152,(R (R Z5823 u103 103) u112 112),Z2152,Z2152⟩,⟨(R Z2889 u88 88),Z6658,(R Z2889 u88 88),(R Z2889 u88 88)⟩,⟨Z3880,Z7689,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4432 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1474 29),Z5517,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z6070,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3259 u128 128),Z6865,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4596,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1737,Z5619,Z1737,Z1737⟩,⟨(R u113 Z2558 113),(R Z6356 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3527,(R Z7340 u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u20 Z996 20),(R Z5213 u79 79),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1971,(R Z5757 u100 100),Z1971,Z1971⟩,⟨Z2786,Z6536,Z2786,Z2786⟩,⟨Z3719,Z7578,Z3719,Z3719⟩⟩,⟨⟨Z1173,(R Z5423 u103 103),Z1173,Z1173⟩,⟨Z2189,(R Z5846 u112 112),Z2189,Z2189⟩,⟨(R Z2969 u60 60),Z6754,(R Z2969 u60 60),(R Z2969 u60 60)⟩,⟨(R (R Z4211 u79 79) u96 96),Z7725,(R (R Z4211 u79 79) u96 96),(R (R Z4211 u79 79) u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29589 ok29589)
