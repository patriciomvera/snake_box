import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s21653 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372026932528314974224) (lf 57349) (lf 57349)) (node (lf 93696104730989123407855654) (lf 15570526312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15906676901) (lf 3350935)) (node (node (lf 112711552835717) (lf 1008911881324724270) (lf 112711552835717) (lf 112711552835717)) (node (lf 8523341879) (lf 140754334695542) (lf 8523341879) (lf 8523341879)) (lf 132507057873101) (lf 3162439)) (node (node (lf 24741763391493) (lf 123159531028552) (lf 24741763391493) (lf 24741763391493)) (node (lf 15638012103) (lf 90169483231246) (lf 15638012103) (lf 15638012103)) (lf 1990771) (lf 783720904101576748)) (node (node (lf 1417261) (lf 936833944040112140) (lf 1417261) (lf 1417261)) (node (lf 16711868629) (lf 17181491270) (lf 16711868629) (lf 16711868629)) (lf 141303956300021) (lf 15034122275))) (node (node (node (lf 1409359877) (lf 9371765736944066543656) (lf 1409359877) (lf 1409359877)) (node (lf 66524279136297) (lf 138004279394360) (lf 66524279136297) (lf 66524279136297)) (lf 16577798375) (lf 3490065)) (node (node (lf 79174434898054) (lf 123158993993780) (lf 79174434898054) (lf 79174434898054)) (node (lf 175926223011896) (lf 13153894408) (lf 175926223011896) (lf 175926223011896)) (lf 9298240007368016167084) (lf 3342697)) (node (node (lf 8412526040113556504708) (lf 16913268940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 936861435992506508) (lf 1044943972181000212) (lf 936861435992506508) (lf 936861435992506508)) (lf 134706483601589) (lf 819750800632234030)) (node (node (lf 61026049777679) (lf 138005084798996) (lf 61026049777679) (lf 61026049777679)) (node (lf 2056415) (lf 1062957271447273528) (lf 2056415) (lf 2056415)) (lf 1153060609606975724) (lf 139653010145315))) (node (node (node (lf 4764803079) (lf 9372062974519473537064) (lf 4764803079) (lf 4764803079)) (node (lf 2056381) (lf 1130538759554515012) (lf 2056381) (lf 2056381)) (lf 108807456308923179341512744) (lf 3211559)) (node (node (lf 14026940557) (lf 1117009268035223606) (lf 14026940557) (lf 14026940557)) (node (lf 117111747289221) (lf 1107993268392067080) (lf 117111747289221) (lf 117111747289221)) (lf 140203773452463) (lf 3416479)) (node (node (lf 8486322024707362447522) (lf 1144046261780856944) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62127843385361) (lf 114360215797796) (lf 62127843385361) (lf 62127843385361)) (lf 69827109511255) (lf 138550546030644)) (node (node (lf 12148170899) (lf 135250333057046) (lf 12148170899) (lf 12148170899)) (node (lf 106994141370981130044981282) (lf 9076734940747651481668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445881521099197104318) (lf 6715425569931664982032))) (node (node (node (lf 1006739467) (lf 9150485875051465343020) (lf 1006739467) (lf 1006739467)) (node (lf 4094074925) (lf 1130537660848177232) (lf 4094074925) (lf 4094074925)) (lf 9150666052579048063176) (lf 3359035)) (node (node (lf 19193643022) (lf 963886881375436864) (lf 19193643022) (lf 19193643022)) (node (lf 57729259987013) (lf 9395404812) (lf 57729259987013) (lf 57729259987013)) (lf 132507192107241) (lf 116557896769552)) (node (node (lf 128104447402149) (lf 138002668584968) (lf 128104447402149) (lf 128104447402149)) (node (lf 8929188018558074372242) (lf 1153049059096592422) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140204310192311) (lf 1080969474624847936)) (node (node (lf 93091568025198314593337364) (lf 1130531060959739942) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1876069) (lf 1153052362060709992) (lf 1876069) (lf 1876069)) (lf 141304224686273) (lf 9150485859658302554128)))) (node (node (node (node (lf 1138821) (lf 9371720700947792756776) (lf 1138821) (lf 1138821)) (node (lf 93696104730988573316399126) (lf 15973179502) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 9003074085041038983332) (lf 3547567)) (node (node (lf 918828891447050372) (lf 123159530815534) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953575607) (lf 9529573384) (lf 12953575607) (lf 12953575607)) (lf 130307900154029) (lf 3457359)) (node (node (lf 99517413531813) (lf 1117015866312949832) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638077641) (lf 130851414065166) (lf 15638077641) (lf 15638077641)) (lf 16443662515) (lf 864785697394393132)) (node (node (lf 11068316684945203691532) (lf 738675560569667598) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 2040023) (lf 134154378182736) (lf 2040023) (lf 2040023)) (lf 17249018103) (lf 16913170627))) (node (node (node (lf 4630618117) (lf 8855337967672552390696) (lf 4630618117) (lf 4630618117)) (node (lf 66524816023593) (lf 135250333057080) (lf 66524816023593) (lf 66524816023593)) (lf 16040911047) (lf 3391773)) (node (node (lf 95667109314694) (lf 1117015864970772532) (lf 95667109314694) (lf 95667109314694)) (node (lf 565315) (lf 16375513096) (lf 565315) (lf 565315)) (lf 62129856929839) (lf 3285391)) (node (node (lf 88858040197222780681601030) (lf 136354475966584) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747527) (lf 13288128534) (lf 7449747527) (lf 7449747527)) (lf 136905641205941) (lf 123156979802158)) (node (node (lf 11142328850567594819598) (lf 137999849668630) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728667) (lf 1044949469739221048) (lf 1728667) (lf 1728667)) (lf 1139548161054703804) (lf 138555109433464))) (node (node (node (lf 4765048839) (lf 918833291573231660) (lf 4765048839) (lf 4765048839)) (node (lf 2056383) (lf 1130517868967493702) (lf 2056383) (lf 2056383)) (lf 132506789404873) (lf 3457321)) (node (node (lf 3556941843) (lf 1080987068085960758) (lf 3556941843) (lf 3556941843)) (node (lf 8412670170696942895236) (lf 1107994367903711240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1144046262788374702) (lf 3441023)) (node (node (lf 1384489) (lf 1135043461646319728) (lf 1384489) (lf 1384489)) (node (lf 132505178579089) (lf 134151425392676) (lf 132505178579089) (lf 132505178579089)) (lf 113038991888536552793096246) (lf 963877534855512118)) (node (node (lf 8929043885775664726162) (lf 11007123492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1876163) (lf 9003074065242245660740) (lf 1876163) (lf 1876163)) (lf 141304359002337) (lf 7379517363785671557136))) (node (node (node (lf 1155085) (lf 1008923975818592300) (lf 1155085) (lf 1155085)) (node (lf 12953559213) (lf 1130534363923857512) (lf 12953559213) (lf 12953559213)) (lf 9150666052579047833768) (lf 3350935)) (node (node (lf 1843393) (lf 9150548936441364922432) (lf 1843393) (lf 1843393)) (node (lf 57729259986953) (lf 107761535320076) (lf 57729259986953) (lf 57729259986953)) (lf 132507192074449) (lf 138549405024272)) (node (node (lf 127554691580068) (lf 138005084798984) (lf 127554691580068) (lf 127554691580068)) (node (lf 1761367) (lf 15570108472) (lf 1761367) (lf 1761367)) (lf 9372063017957968232630) (lf 112163609403464)) (node (node (lf 1098981675319574692) (lf 1107976778201088038) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 7047258149) (lf 141303419248833) (lf 1080976070419546128)))) (node (node (node (node (lf 1204359) (lf 7379508369780556333096) (lf 1204359) (lf 1204359)) (node (lf 135252212596902) (lf 16510050422) (lf 135252212596902) (lf 135252212596902)) (lf 7047274567) (lf 3293449)) (node (node (lf 139279) (lf 138553498910766) (lf 139279) (lf 139279)) (node (lf 17114325175) (lf 108856348950536) (lf 17114325175) (lf 17114325175)) (lf 139104396091597) (lf 3514795)) (node (node (lf 125906229469349) (lf 1135043458961965128) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912724082885) (lf 882783596854050830) (lf 114912724082885) (lf 114912724082885)) (lf 2007157) (lf 123156845396003)) (node (node (lf 11068532865973856010252) (lf 1130531059349127182) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1745097) (lf 17181769832) (lf 1745097) (lf 1745097)) (lf 16712114409) (lf 131956428636227))) (node (node (node (lf 11074117765) (lf 138552156684328) (lf 11074117765) (lf 11074117765)) (node (lf 516147) (lf 936856485035114564) (lf 516147) (lf 516147)) (lf 15503777959) (lf 3473695)) (node (node (lf 44531361898505) (lf 7896071254737473241142) (lf 44531361898505) (lf 44531361898505)) (node (lf 1663171) (lf 114354578456584) (lf 1663171) (lf 1663171)) (lf 7584210991) (lf 3178869)) (node (node (lf 96218610196615) (lf 1080987070233444438) (lf 96218610196615) (lf 96218610196615)) (node (lf 183625824469062) (lf 936857579513495574) (lf 183625824469062) (lf 183625824469062)) (lf 139104664330421) (lf 1144009973803499566)) (node (node (lf 1071961176664260774) (lf 138001863180310) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 17114603743) (lf 140753058463800) (lf 17114603743) (lf 17114603743)) (lf 210015244632126) (lf 1008898685171728400))) (node (node (node (lf 108862792384647) (lf 1008906383632285740) (lf 108862792384647) (lf 108862792384647)) (node (lf 1400987) (lf 1107994370387132486) (lf 1400987) (lf 1400987)) (lf 136905372803301) (lf 3408175)) (node (node (lf 5838659603) (lf 9150666024534118629430) (lf 5838659603) (lf 5838659603)) (node (lf 98531217821732469624815622) (lf 140751447654408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129856946281) (lf 756694357259911184)) (node (node (lf 31338833174537) (lf 91269867290632) (lf 31338833174537) (lf 31338833174537)) (node (lf 1080987069898653896) (lf 8707745998485074772004) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 140204444672215) (lf 1116999922186387510)) (node (node (lf 29140480991253) (lf 11141341222) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892547) (lf 9076843028238220197958) (lf 1892547) (lf 1892547)) (lf 141304358969537) (lf 9371765723749927010320))) (node (node (node (lf 3020005381) (lf 1117015864433901612) (lf 3020005381) (lf 3020005381)) (node (lf 16980091053) (lf 1130537662727225452) (lf 16980091053) (lf 16980091053)) (lf 15906726059) (lf 3473729)) (node (node (lf 352291) (lf 1117015865776078912) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 129751768203276) (lf 57729796874249) (lf 57729796874249)) (lf 141303419347153) (lf 900812295390167080)) (node (node (lf 3154485291) (lf 85221546573836) (lf 3154485291) (lf 3154485291)) (node (lf 14430134471) (lf 2097208) (lf 14430134471) (lf 14430134471)) (lf 2039929) (lf 1117002671837872200)) (node (node (lf 134153036538020) (lf 1269816) (lf 134153036538020) (lf 134153036538020)) (lf 7852564517) (lf 9482770504547611443392) (lf 1117009265485086736)))) (node (node (node (node (lf 1597579) (lf 7379517376979811090472) (lf 1597579) (lf 1597579)) (node (lf 31339772813353) (lf 138001863180344) (lf 31339772813353) (lf 31339772813353)) (lf 7986798663) (lf 3244301)) (node (node (lf 385039) (lf 9371765743541136310324) (lf 385039) (lf 385039)) (node (lf 1441187619047702584) (lf 1062939679260966920) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 139104127590573) (lf 3178857)) (node (node (lf 6641602578041397330052) (lf 123159665279062) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724033677) (lf 9076734911060837531662) (lf 114912724033677) (lf 114912724033677)) (lf 139104933028083) (lf 1116987276527599660)) (node (node (lf 1062944631225090188) (lf 107762541953044) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2040009) (lf 17181818990) (lf 2040009) (lf 2040009)) (lf 2089211) (lf 136354475827320))) (node (node (node (lf 1105927) (lf 1080987067146436648) (lf 1105927) (lf 1105927)) (node (lf 1564861) (lf 1130533261996294212) (lf 1564861) (lf 1564861)) (lf 66528037642281) (lf 3227941)) (node (node (lf 1225023080250834952) (lf 1008916279908171830) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11953940559313576148996) (lf 17180327944) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 140203907735783) (lf 3449251)) (node (node (lf 127004935774343) (lf 9150666042126304673878) (lf 127004935774343) (lf 127004935774343)) (node (lf 1712209) (lf 91270471270436) (lf 1712209) (lf 1712209)) (lf 9298276040563618382004) (lf 123157383241780)) (node (node (lf 8781505959233624260750) (lf 138004279394326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843409) (lf 8707755023276515573828) (lf 1843409) (lf 1843409)) (lf 141304358887647) (lf 8855211853688846254096))) (node (node (node (lf 79791760605864921497911300) (lf 918844286689673260) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1548349) (lf 1044949473161969744) (lf 1548349) (lf 1548349)) (lf 136905372803273) (lf 3391797)) (node (node (lf 1269899) (lf 1008916280579260480) (lf 1269899) (lf 1269899)) (node (lf 8486466154191170060422) (lf 140753998102536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1657386792662171752) (lf 864780748316999696)) (node (node (lf 57728185999397) (lf 10402332680) (lf 57728185999397) (lf 57728185999397)) (node (lf 16309199059) (lf 127554489745446) (lf 16309199059) (lf 16309199059)) (lf 140204310421719) (lf 112163072270400)) (node (node (lf 64325255864341) (lf 891803996086911014) (lf 64325255864341) (lf 64325255864341)) (node (lf 1925283) (lf 1153056757825585222) (lf 1925283) (lf 1925283)) (lf 141304224751857) (lf 918844284810625040))) (node (node (node (lf 112711552835723) (lf 7896026214343152943150) (lf 112711552835723) (lf 112711552835723)) (node (lf 532543) (lf 1130538762373087342) (lf 532543) (lf 532543)) (lf 62129722712109) (lf 3178821)) (node (node (lf 1400995) (lf 1135039060378517568) (lf 1400995) (lf 1400995)) (node (lf 13490512069) (lf 936825693676175372) (lf 13490512069) (lf 13490512069)) (lf 1085498367919587536) (lf 123156577148968)) (node (node (lf 11611234443) (lf 16845471756) (lf 11611234443) (lf 11611234443)) (node (lf 135804653068487) (lf 17181474884) (lf 135804653068487) (lf 135804653068487)) (lf 66528306077753) (lf 15034056899)) (node (node (lf 65424767508519) (lf 13288824902) (lf 65424767508519) (lf 65424767508519)) (lf 15638241477) (lf 3195139) (lf 138553498664976))))) (node (node (node (node (node (lf 90119) (lf 9372062961325334003728) (lf 90119) (lf 90119)) (node (lf 93696104730989123407855638) (lf 16846225512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16443547845) (lf 3449251)) (node (node (lf 774698310208405636) (lf 1008916279371300910) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 516143) (lf 9395339272) (lf 516143) (lf 516143)) (lf 132507057873069) (lf 3293511)) (node (node (lf 29139809902597) (lf 1080980472224153672) (lf 29139809902597) (lf 29139809902597)) (node (lf 14027399365) (lf 9529917454) (lf 14027399365) (lf 14027399365)) (lf 7986913395) (lf 878297596391964716)) (node (node (lf 24741897609229) (lf 1044920335097200652) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761493) (lf 127557308317776) (lf 1761493) (lf 1761493)) (lf 136905775554793) (lf 15034122307))) (node (node (node (lf 2483101701) (lf 1008911880922071080) (lf 2483101701) (lf 2483101701)) (node (lf 35737953542185) (lf 130852286480440) (lf 35737953542185) (lf 35737953542185)) (lf 15638257863) (lf 3178773)) (node (node (lf 783705509597364358) (lf 123159530864692) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 17248559295) (lf 13288128520) (lf 17248559295) (lf 17248559295)) (lf 8855504637150434525356) (lf 3195245)) (node (node (lf 1368103) (lf 139653010784382) (lf 1368103) (lf 1368103)) (node (lf 1062963875027697804) (lf 11006148630) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 139104933028069) (lf 112161864310830)) (node (node (lf 11142112669538808283150) (lf 17181925396) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1826971) (lf 936857579513495608) (lf 1826971) (lf 1826971)) (lf 9445872513900345131196) (lf 139653010448510))) (node (node (node (lf 1543626759) (lf 1144052855092527144) (lf 1543626759) (lf 1543626759)) (node (lf 1564851) (lf 140750642962500) (lf 1564851) (lf 1564851)) (lf 108807751456828358694338600) (lf 3260711)) (node (node (lf 114358941237388) (lf 1008923976489680950) (lf 114358941237388) (lf 114358941237388)) (node (lf 8412670172896167502018) (lf 140750642249736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1144046262788374758) (lf 3359103)) (node (node (lf 8486285992611741450374) (lf 138555109933176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 132505178579145) (lf 127554355527716) (lf 132505178579145) (lf 132505178579145)) (lf 69827109511223) (lf 1144013272338382900)) (node (node (lf 16308936883) (lf 138005219033110) (lf 16308936883) (lf 16308936883)) (node (lf 1892581) (lf 1153035866970128452) (lf 1892581) (lf 1892581)) (lf 9408965512754617893054) (lf 7379508356586416799760))) (node (node (node (lf 9597722763) (lf 116561924161580) (lf 9597722763) (lf 9597722763)) (node (lf 499765) (lf 1107999867945271376) (lf 499765) (lf 499765)) (lf 9150666052579048063144) (lf 3391803)) (node (node (lf 157234323701774) (lf 123159530963008) (lf 157234323701774) (lf 157234323701774)) (node (lf 40136939708425) (lf 90169349013516) (lf 40136939708425) (lf 40136939708425)) (lf 141303419363565) (lf 123154966536208)) (node (node (lf 11342758052) (lf 127553751547912) (lf 11342758052) (lf 11342758052)) (node (lf 14295916741) (lf 13153894456) (lf 14295916741) (lf 14295916741)) (lf 135805189939383) (lf 1116998271643877440)) (node (node (lf 93091568025198314593222676) (lf 1130533259983028262) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7315726437) (lf 1153055660595642472) (lf 7315726437) (lf 7315726437)) (lf 141304224555201) (lf 1135017066924408848)))) (node (node (node (node (lf 1335429) (lf 7379481348182792060968) (lf 1335429) (lf 1335429)) (node (lf 104465887019174) (lf 16846274670) (lf 104465887019174) (lf 104465887019174)) (lf 1892455) (lf 3178761)) (node (node (lf 918828891648401540) (lf 1008923975952810030) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953575599) (lf 78069083783176) (lf 12953575599) (lf 12953575599)) (lf 139104396091621) (lf 3359063)) (node (node (lf 95119098552453) (lf 138553499123784) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044949476249747652) (lf 134149948997646) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16577880275) (lf 112161730093100)) (node (node (lf 11068532865973856059428) (lf 747682759824424974) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15101239497) (lf 135253889826896) (lf 15101239497) (lf 15101239497)) (lf 16712130793) (lf 123159664312387))) (node (node (node (lf 2483200005) (lf 1135017068535021608) (lf 2483200005) (lf 2483200005)) (node (lf 11511308765289750364200) (lf 138005219033144) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 16040911015) (lf 3359007)) (node (node (lf 1187857) (lf 138553498959924) (lf 1187857) (lf 1187857)) (node (lf 581699) (lf 2097160) (lf 581699) (lf 581699)) (lf 62129856897071) (lf 3375473)) (node (node (lf 88859811084653856798556166) (lf 16913268948) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436399631) (lf 891820483057057814) (lf 5436399631) (lf 5436399631)) (lf 136905641074869) (lf 123158389964846)) (node (node (lf 96218744414351) (lf 1269782) (lf 96218744414351) (lf 96218744414351)) (node (lf 2056395) (lf 1062963868517138488) (lf 2056395) (lf 2056395)) (lf 2089087) (lf 6420223621556246741008))) (node (node (node (lf 11208351879) (lf 7896017206044386557996) (lf 11208351879) (lf 11208351879)) (node (lf 1466539) (lf 1044943975603830854) (lf 1466539) (lf 1466539)) (lf 132506789404841) (lf 3375405)) (node (node (lf 3556941829) (lf 1117015865104990262) (lf 3556941829) (lf 3556941829)) (node (lf 8412670172895966150788) (lf 140750776483848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1144046262788341934) (lf 3473791)) (node (node (lf 31338833174565) (lf 9372063014101892137072) (lf 31338833174565) (lf 31338833174565)) (node (lf 132506252353737) (lf 135250937036836) (lf 132506252353737) (lf 132506252353737)) (lf 140204444672243) (lf 123157516566563)) (node (node (lf 1482805) (lf 16845668388) (lf 1482805) (lf 1482805)) (node (lf 1876131) (lf 8560226107782356140102) (lf 1876131) (lf 1876131)) (lf 141304359002305) (lf 1008906381753237520))) (node (node (node (lf 1140957195) (lf 9150548925446248644652) (lf 1140957195) (lf 1140957195)) (node (lf 16980123837) (lf 1108013062084804712) (lf 16980123837) (lf 16980123837)) (lf 9150666052578913616040) (lf 3375425)) (node (node (lf 15033958544) (lf 1135024766727143488) (lf 15033958544) (lf 15033958544)) (node (lf 57729796874309) (lf 108861046964236) (lf 57729796874309) (lf 57729796874309)) (lf 141303419363537) (lf 774711505823563816)) (node (node (lf 15570641062) (lf 138005219033096) (lf 15570641062) (lf 15570641062)) (node (lf 65426780905495) (lf 15838576696) (lf 65426780905495) (lf 65426780905495)) (lf 9150697582724241866934) (lf 963880284506996808)) (node (node (lf 134153036538034) (lf 1130538757541249062) (lf 134153036538034) (lf 134153036538034)) (lf 7315693637) (lf 9482770506747171700960) (lf 963886878154211344)))) (node (node (node (node (lf 1335431) (lf 954862088323760168) (lf 1335431) (lf 1335431)) (node (lf 135252682399910) (lf 16846340214) (lf 135252682399910) (lf 135252682399910)) (lf 7047274535) (lf 3326217)) (node (node (lf 3154255887) (lf 1144037462332391470) (lf 3154255887) (lf 3154255887)) (node (lf 17114325167) (lf 114354578178056) (lf 17114325167) (lf 17114325167)) (lf 139104396091565) (lf 3162467)) (node (node (lf 99517413499013) (lf 9372062992111659581512) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871749) (lf 891790796243009550) (lf 130305886871749) (lf 130305886871749)) (lf 66528306159669) (lf 123156846370860)) (node (node (lf 130303739076749) (lf 137999715434516) (lf 130303739076749) (lf 130303739076749)) (node (lf 2040021) (lf 130857722298476) (lf 2040021) (lf 2040021)) (lf 17249018089) (lf 131956429316208))) (node (node (node (lf 13221601413) (lf 123159530766376) (lf 13221601413) (lf 13221601413)) (node (lf 516139) (lf 1130517868833275972) (lf 516139) (lf 516139)) (lf 1908841) (lf 3490079)) (node (node (lf 44531361882121) (lf 1008911881861595190) (lf 44531361882121) (lf 44531361882121)) (node (lf 1728707) (lf 127550328602632) (lf 1728707) (lf 1728707)) (lf 8523735087) (lf 3252619)) (node (node (lf 127005338443943) (lf 1117015867252473942) (lf 127005338443943) (lf 127005338443943)) (node (lf 183623811121166) (lf 1044949469739221014) (lf 183623811121166) (lf 183623811121166)) (lf 134705544077493) (lf 819754099167117364)) (node (node (lf 1071952929991475342) (lf 108862053597206) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 17114587351) (lf 140753863868472) (lf 17114587351) (lf 17114587351)) (lf 1720444884563640382) (lf 8855193839290336739344))) (node (node (node (lf 40134926016521) (lf 7379562415175108132908) (lf 40134926016521) (lf 40134926016521)) (node (lf 2056363) (lf 1130538759688732742) (lf 2056363) (lf 2056363)) (lf 132506789388457) (lf 3457327)) (node (node (lf 5838921751) (lf 9372026953419035902006) (lf 5838921751) (lf 5838921751)) (node (lf 1035945575462789314) (lf 1108013059601661960) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 62129856946257) (lf 774708755769425936)) (node (node (lf 57728185999399) (lf 137999849668616) (lf 57728185999399) (lf 57728185999399)) (node (lf 1008921229187940496) (lf 8707755005684329529380) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 140204444672183) (lf 138550680248374)) (node (node (lf 64324987412517) (lf 16845684774) (lf 64324987412517) (lf 64324987412517)) (node (lf 1892515) (lf 1153049061244076102) (lf 1892515) (lf 1892515)) (lf 141304358904033) (lf 954868683783012368))) (node (node (node (lf 9887652990688889487364) (lf 138553498894380) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1564735) (lf 140754334613612) (lf 1564735) (lf 1564735)) (lf 16040943819) (lf 3506497)) (node (node (lf 417827) (lf 138553499058240) (lf 417827) (lf 417827)) (node (lf 12101532530700077023300) (lf 130851279847436) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 141303419314385) (lf 112161461657640)) (node (node (lf 3154468875) (lf 738675560435449868) (lf 3154468875) (lf 3154468875)) (node (lf 14967038151) (lf 108864805060676) (lf 14967038151) (lf 14967038151)) (lf 66528440393833) (lf 138551888470088)) (node (node (lf 1499191) (lf 2056248) (lf 1499191) (lf 1499191)) (lf 6778560549) (lf 9482761497348356702400) (lf 1008923973939544080)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008906383363850280) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 66524279136309) (lf 138001997414456) (lf 66524279136309) (lf 66524279136309)) (lf 7986798631) (lf 3375377)) (node (node (lf 96216999387275) (lf 1008911881727377460) (lf 96216999387275) (lf 96216999387275)) (node (lf 1441187619047702584) (lf 11140382728) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 130307497500845) (lf 3211625)) (node (node (lf 8412526040113757855906) (lf 1144031966787518550) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130306155323533) (lf 1153035863346249742) (lf 130306155323533) (lf 130306155323533)) (lf 136905641320661) (lf 138550009159724)) (node (node (lf 1062952877763674252) (lf 138001863180308) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1117015867253227720) (lf 891820483057057848) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2056435) (lf 16913268899))) (node (node (node (lf 1006706695) (lf 1117015864165466152) (lf 1006706695) (lf 1006706695)) (node (lf 1548467) (lf 1071964473856475204) (lf 1548467) (lf 1548467)) (lf 62129453998121) (lf 3309861)) (node (node (lf 9731956877) (lf 123158994010166) (lf 9731956877) (lf 9731956877)) (node (lf 1459221259480481796) (lf 891820483057057800) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 132507192058031) (lf 3539321)) (node (node (lf 100617059360903) (lf 9372026971011221946454) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583965257) (lf 11006312484) (lf 7583965257) (lf 7583965257)) (lf 9150688575524852891828) (lf 123157382455348)) (node (node (lf 1466419) (lf 138004547862550) (lf 1466419) (lf 1466419)) (node (lf 2105569) (lf 9076689904751377694788) (lf 2105569) (lf 2105569)) (lf 9445881521099734106334) (lf 7379481334988652527632))) (node (node (node (lf 9740205152082650513412) (lf 7896107278036934131756) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362575925) (lf 1130531063778312272) (lf 4362575925) (lf 4362575925)) (lf 136905372803241) (lf 3359031)) (node (node (lf 156134677839884) (lf 9150485886046581620800) (lf 156134677839884) (lf 156134677839884)) (node (lf 1035945575395639430) (lf 78074720927756) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1657386792662171728) (lf 900799095143686160)) (node (node (lf 57727112224777) (lf 16844783624) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916691) (lf 134151559610406) (lf 14295916691) (lf 14295916691)) (lf 140204310421687) (lf 116561117995072)) (node (node (lf 64324987297813) (lf 1130512369261789222) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990851) (lf 9076843033735778336848) (lf 1990851) (lf 1990851)) (lf 141304224751841) (lf 954873081829589008))) (node (node (node (lf 95117487743109) (lf 1008906383766503470) (lf 95117487743109) (lf 95117487743109)) (node (lf 8523358271) (lf 1130538762775740532) (lf 8523358271) (lf 8523358271)) (lf 13429734148749317144620) (lf 3195205)) (node (node (lf 1466531) (lf 9372062987713613070400) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 9076734909961325903884) (lf 128106595147973) (lf 128106595147973)) (lf 1153054011731837136) (lf 123158389915688)) (node (node (lf 15772000427) (lf 85221546852364) (lf 15772000427) (lf 15772000427)) (node (lf 1108007568553951430) (lf 114362497499206) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 13872496543863466164280) (lf 131955087138928)) (node (node (lf 65424767508503) (lf 16845946950) (lf 65424767508503) (lf 65424767508503)) (lf 15638241445) (lf 3219847) (lf 1144037460319125520))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6641602578033813061672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93696104703966975552176150) (lf 15838961772) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 16443547813) (lf 3482023)) (node (node (lf 918813498284261508) (lf 8855337970971087274030) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8523341871) (lf 76969572139016) (lf 8523341871) (lf 8523341871)) (lf 139104127639757) (lf 3457353)) (node (node (lf 88255274378863047984037892) (lf 1117009269243183176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035269) (lf 114358739402766) (lf 128107132035269) (lf 128107132035269)) (lf 16577896691) (lf 810742501865848876)) (node (node (lf 33538124849165) (lf 1098963530625744908) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843415) (lf 129756331606096) (lf 1843415) (lf 1843415)) (lf 16712130805) (lf 15034122435))) (node (node (node (lf 4630585349) (lf 918844286421237800) (lf 4630585349) (lf 4630585349)) (node (lf 66524816023605) (lf 138004682096696) (lf 66524816023605) (lf 66524816023605)) (lf 15638257831) (lf 3277079)) (node (node (lf 95667176464522) (lf 1008923976355463220) (lf 95667176464522) (lf 95667176464522)) (node (lf 17248559293) (lf 13959299080) (lf 17248559293) (lf 17248559293)) (lf 9298226494919463764140) (lf 3244397)) (node (node (lf 30239724216359) (lf 123159665344598) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062962225558880396) (lf 11140382742) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 139104933028053) (lf 116559910821934)) (node (node (lf 11142328842320922066958) (lf 90170355646486) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1728715) (lf 1062958370958917688) (lf 1728715) (lf 1728715)) (lf 1153060609606975676) (lf 139653010145347))) (node (node (node (lf 2617434119) (lf 1008901985585709100) (lf 2617434119) (lf 2617434119)) (node (lf 1564843) (lf 140754334285892) (lf 1564843) (lf 1564843)) (lf 108807751488355205487591464) (lf 3309863)) (node (node (lf 1543675923) (lf 8855401025763917086774) (lf 1543675923) (lf 1543675923)) (node (lf 7822338331541218279556) (lf 936857579513495560) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9372026984762366017710) (lf 3383707)) (node (node (lf 8486322021408760414342) (lf 1144050659827368056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724066449) (lf 129753378816036) (lf 114912724066449) (lf 114912724066449)) (lf 66528440148023) (lf 864791194952532022)) (node (node (lf 12282388627) (lf 747687708499165220) (lf 12282388627) (lf 12282388627)) (node (lf 1925349) (lf 9076843027138708570180) (lf 1925349) (lf 1925349)) (lf 141304359002361) (lf 1008905282241593360))) (node (node (node (lf 11476787339) (lf 123158993928236) (lf 11476787339) (lf 11476787339)) (node (lf 499757) (lf 140751448268880) (lf 499757) (lf 499757)) (lf 8855486620552901755048) (lf 3506491)) (node (node (lf 1581201) (lf 1008923977160769600) (lf 1581201) (lf 1581201)) (node (lf 57729796874311) (lf 91268860657676) (lf 57729796874311) (lf 57729796874311)) (lf 132507192107217) (lf 123158389719056)) (node (node (lf 127554691580068) (lf 138004279394312) (lf 127554691580068) (lf 127554691580068)) (node (lf 16443416773) (lf 13288128568) (lf 16443416773) (lf 16443416773)) (lf 9372063017957968363734) (lf 138551351337024)) (node (node (lf 134702322573477) (lf 1071947981182058534) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852597349) (lf 1153056760107286632) (lf 7852597349) (lf 7852597349)) (lf 141303956250817) (lf 9371846788543219826704)))) (node (node (node (node (lf 1597573) (lf 1008901985317273640) (lf 1597573) (lf 1597573)) (node (lf 1107989974220161190) (lf 16375832692) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7449944167) (lf 3211529)) (node (node (lf 1171471) (lf 1080987067549089838) (lf 1171471) (lf 1171471)) (node (lf 17114341567) (lf 3758260232) (lf 17114341567) (lf 17114341567)) (lf 132507057823949) (lf 3424599)) (node (node (lf 125905692598437) (lf 1144037464077221960) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772262603) (lf 135249460641806) (lf 15772262603) (lf 15772262603)) (lf 16577880243) (lf 112163273670700)) (node (node (lf 11068532857727317475340) (lf 10403037198) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1843413) (lf 129757942218856) (lf 1843413) (lf 1843413)) (lf 141303956283625) (lf 123159665205334))) (node (node (node (lf 4630683653) (lf 9371846801737359360040) (lf 4630683653) (lf 4630683653)) (node (lf 516157) (lf 17181925432) (lf 516157) (lf 516157)) (lf 16577781959) (lf 3408159)) (node (node (lf 9346855575561) (lf 1144037462735044660) (lf 9346855575561) (lf 9346855575561)) (node (lf 1614019) (lf 107756703383560) (lf 1614019) (lf 1614019)) (lf 8523751535) (lf 3457393)) (node (node (lf 88859811120682653817520134) (lf 139653010849918) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449747471) (lf 936856480001851414) (lf 7449747471) (lf 7449747471)) (lf 139104664461525) (lf 1116988376039227438)) (node (node (lf 131403384938639) (lf 2056214) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663131) (lf 1071971067906097208) (lf 1663131) (lf 1663131)) (lf 210015244697710) (lf 6715371526736136437776))) (node (node (node (lf 13355835527) (lf 1008905284120641580) (lf 13355835527) (lf 13355835527)) (node (lf 1466523) (lf 1130531063107223622) (lf 1466523) (lf 1466523)) (lf 136904835915945) (lf 3391789)) (node (node (lf 1243022085866012676) (lf 138553498976310) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1630279) (lf 1044949469739221000) (lf 1630279) (lf 1630279)) (lf 1144045712696983726) (lf 3506559)) (node (node (lf 22542605918217) (lf 16844488712) (lf 22542605918217) (lf 22542605918217)) (node (lf 132505178546321) (lf 17181212708) (lf 132505178546321) (lf 132505178546321)) (lf 136905775538359) (lf 123157516673078)) (node (node (lf 31339638579221) (lf 137999715598372) (lf 31339638579221) (lf 31339638579221)) (node (lf 1925351) (lf 9076734941847163109446) (lf 1925351) (lf 1925351)) (lf 141304358969585) (lf 8855256889685120040976))) (node (node (node (lf 3020005387) (lf 9371909854331165917228) (lf 3020005387) (lf 3020005387)) (node (lf 12685058221) (lf 1130538761970434152) (lf 12685058221) (lf 12685058221)) (lf 7449976939) (lf 3408193)) (node (node (lf 303139) (lf 9371909865326282195008) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 114358605185036) (lf 44535120437257) (lf 44535120437257)) (lf 141303419347177) (lf 810740302842593320)) (node (node (lf 15570641060) (lf 17181925384) (lf 15570641060) (lf 15570641060)) (node (lf 188024407908422) (lf 15972810808) (lf 188024407908422) (lf 188024407908422)) (lf 9372063017957162926262) (lf 123158724673603)) (node (node (lf 134152566751396) (lf 140748629696550) (lf 134152566751396) (lf 134152566751396)) (lf 7315693605) (lf 9482770506747171569856) (lf 123159530569744)))) (node (node (node (node (lf 1597575) (lf 1008905283852206120) (lf 1597575) (lf 1597575)) (node (lf 1107989974220161190) (lf 2097307) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7449927751) (lf 3178765)) (node (node (lf 122891) (lf 1008906384169156660) (lf 122891) (lf 122891)) (node (lf 1581121) (lf 127550328324104) (lf 1581121) (lf 1581121)) (lf 132507057627309) (lf 3309923)) (node (node (lf 125906229502117) (lf 15034122444) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713566560397) (lf 936826793187803150) (lf 112713566560397) (lf 112713566560397)) (lf 66528306044981) (lf 123156845584428)) (node (node (lf 846771849111306380) (lf 1269780) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843401) (lf 135255768875116) (lf 1843401) (lf 1843401)) (lf 1153058410315284712) (lf 136354475212835))) (node (node (node (lf 13221798021) (lf 1008923975550156840) (lf 13221798021) (lf 13221798021)) (node (lf 417835) (lf 1044942876092203076) (lf 417835) (lf 417835)) (lf 66528037642343) (lf 3178789)) (node (node (lf 1224988445433233416) (lf 9150449851752004452406) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1613893) (lf 129749620293640) (lf 1613893) (lf 1613893)) (lf 140203907735787) (lf 3342711)) (node (node (lf 100616656707719) (lf 138553499238486) (lf 100616656707719) (lf 100616656707719)) (node (lf 183625824469006) (lf 140751447654422) (lf 183625824469006) (lf 183625824469006)) (lf 9298276040563618513108) (lf 864790095440904244)) (node (node (lf 1071961176664260750) (lf 114359611818006) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843423) (lf 140753998102584) (lf 1843423) (lf 1843423)) (lf 141304358953199) (lf 7379472327789397770256))) (node (node (node (lf 9740061023700435124228) (lf 7896071249239915102252) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2056347) (lf 140750777180230) (lf 2056347) (lf 2056347)) (lf 136904835899561) (lf 3506479)) (node (node (lf 10256777044238822162438) (lf 1144052856032051254) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 963880284776317062) (lf 140753058463752) (lf 963880284776317062) (lf 963880284776317062)) (lf 62129856913489) (lf 810737552788455440)) (node (node (lf 57727112241161) (lf 1269768) (lf 57727112241161) (lf 57727112241161)) (node (lf 1080987069898653840) (lf 11140530214) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 136905775440055) (lf 1144014371850010678)) (node (node (lf 31339638464533) (lf 137999849816102) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990891) (lf 9003074066341757288518) (lf 1990891) (lf 1990891)) (lf 141304358904001) (lf 8855301925681393827856))) (node (node (node (lf 95117487743115) (lf 1144037462198173740) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362592311) (lf 1130537662861443182) (lf 4362592311) (lf 4362592311)) (lf 9224444023324234301610) (lf 3522881)) (node (node (lf 1351843) (lf 1144037463540351040) (lf 1351843) (lf 1351843)) (node (lf 12101532530700077023240) (lf 134149814779916) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 9445818464107210014928) (lf 123156576927779)) (node (node (lf 7181033515) (lf 747682759690207244) (lf 7181033515) (lf 7181033515)) (node (lf 16577650887) (lf 114362363281476) (lf 16577650887) (lf 16577650887)) (lf 66528440393785) (lf 1144024269602144328)) (node (node (lf 31339772796967) (lf 13154607172) (lf 31339772796967) (lf 31339772796967)) (lf 15906709733) (lf 3162371) (lf 1080987065535823888)))) (node (node (node (node (lf 1089541) (lf 9150404808059149271080) (lf 1089541) (lf 1089541)) (node (lf 35737953558569) (lf 114359611818040) (lf 35737953558569) (lf 35737953558569)) (lf 6912794663) (lf 3408145)) (node (node (lf 96216999387271) (lf 8855301945472603127860) (lf 96216999387271) (lf 96216999387271)) (node (lf 175926223028284) (lf 140748628738056) (lf 175926223028284) (lf 175926223028284)) (lf 139104127393965) (lf 3228009)) (node (node (lf 8412490009117514285188) (lf 131956429389936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130305886822541) (lf 11006148628) (lf 130305886822541) (lf 130305886822541)) (lf 139104664576213) (lf 1144008874291871788)) (node (node (lf 1062952877763625100) (lf 138004279394324) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1827027) (lf 936856480001851448) (lf 1827027) (lf 1827027)) (lf 2056427) (lf 16913268803))) (node (node (node (lf 1543577607) (lf 138553498861608) (lf 1543577607) (lf 1543577607)) (node (lf 1548459) (lf 1130537660042870852) (lf 1548459) (lf 1548459)) (lf 66527500509225) (lf 3326245)) (node (node (lf 114908697059469) (lf 1144026467752984630) (lf 114908697059469) (lf 114908697059469)) (node (lf 117111747322053) (lf 1044942872669356040) (lf 117111747322053) (lf 117111747322053)) (lf 140203907735727) (lf 3187075)) (node (node (lf 127005875364007) (lf 1117024664016584816) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416017) (lf 107763145932836) (lf 5436416017) (lf 5436416017)) (lf 9298276040562678857908) (lf 123158390014004)) (node (node (lf 3691421747) (lf 130852286480406) (lf 3691421747) (lf 3691421747)) (node (lf 17248821457) (lf 1153030369411907652) (lf 17248821457) (lf 17248821457)) (lf 9445881521099734106302) (lf 1008901983706660880))) (node (node (node (lf 9740205152083120300038) (lf 1008916279237083180) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4362575917) (lf 1071971070926241872) (lf 4362575917) (lf 4362575917)) (lf 132506789159081) (lf 3424567)) (node (node (lf 157234323701774) (lf 963882483328925760) (lf 157234323701774) (lf 157234323701774)) (node (lf 1646665) (lf 639588116658765836) (lf 1646665) (lf 1646665)) (lf 1657386792662138960) (lf 112163273441296)) (node (node (lf 57728185999369) (lf 138001863180296) (lf 57728185999369) (lf 57728185999369)) (node (lf 16309215443) (lf 17181229094) (lf 16309215443) (lf 16309215443)) (lf 140204310323415) (lf 123158187761728)) (node (node (lf 93089501971846011145191444) (lf 1130517866820010022) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1990819) (lf 1153049061915164752) (lf 1990819) (lf 1990819)) (lf 141304224751809) (lf 1008916277358034960))) (node (node (node (lf 112709673787525) (lf 9150404811357684154414) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228309039) (lf 140753864188020) (lf 4228309039) (lf 4228309039)) (lf 1639370194860933164) (lf 3293509)) (node (node (lf 1351717) (lf 123158994157640) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 1153035863212032012) (lf 14027399367) (lf 14027399367)) (lf 1153054011731804368) (lf 138549740724264)) (node (node (lf 11745452171) (lf 882790748511567884) (lf 11745452171) (lf 11745452171)) (node (lf 15101255893) (lf 127556637229126) (lf 15101255893) (lf 15101255893)) (lf 1693419988264484920) (lf 16913105091)) (node (node (lf 65424633258007) (lf 13959913552) (lf 65424633258007) (lf 65424633258007)) (lf 16443613413) (lf 3293443) (lf 9150666003643397701648))))) (node (node (node (node (node (lf 1106053) (lf 1008900885805629480) (lf 1106053) (lf 1106053)) (node (lf 93696104730989123407757334) (lf 16846258284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15369543845) (lf 3514795)) (node (node (lf 918828891648401546) (lf 123158993944622) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1040447) (lf 1044912086343319560) (lf 1040447) (lf 1040447)) (lf 139104127639725) (lf 3359055)) (node (node (lf 88255274414891845003001860) (lf 1080987069293920328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 127552879132686) (lf 15638012101) (lf 15638012101)) (lf 16443662547) (lf 819749701120606252)) (node (node (lf 59926403915789) (lf 1107970729880502284) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761481) (lf 130855843250256) (lf 1761481) (lf 1761481)) (lf 141303956300009) (lf 16913170595))) (node (node (node (lf 2483134469) (lf 1008916278968647720) (lf 2483134469) (lf 2483134469)) (node (lf 66524279119913) (lf 138005084799032) (lf 66524279119913) (lf 66524279119913)) (lf 16577847527) (lf 3375389)) (node (node (lf 95667176464518) (lf 1080987067951743028) (lf 95667176464518) (lf 95667176464518)) (node (lf 140750441922748) (lf 15570108424) (lf 140750441922748) (lf 140750441922748)) (lf 1957999) (lf 3342701)) (node (node (lf 56628540153895) (lf 131956429455472) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062963875027648652) (lf 936839987327189014) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 139104933028021) (lf 123156979630115)) (node (node (lf 11142328850567594852366) (lf 91269867290646) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2056403) (lf 1107994367903711288) (lf 2056403) (lf 2056403)) (lf 1153060609606910140) (lf 139653010710654))) (node (node (node (lf 4764917767) (lf 7379508371979579588652) (lf 4764917767) (lf 4764917767)) (node (lf 1564827) (lf 936857584546742342) (lf 1564827) (lf 1564827)) (lf 108807751488355205353373736) (lf 3326247)) (node (node (lf 115460667555987) (lf 9371909859828724056118) (lf 115460667555987) (lf 115460667555987)) (node (lf 8412634141899923931268) (lf 1044943972181000200) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1080995317913796782) (lf 3408255)) (node (node (lf 8486322024707295297670) (lf 139654889996414) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132506252353741) (lf 130852890460196) (lf 132506252353741) (lf 132506252353741)) (lf 69826975031351) (lf 900827140072210486)) (node (node (lf 16308953267) (lf 1130494776941264932) (lf 16308953267) (lf 16308953267)) (node (lf 1990885) (lf 1153049061109858372) (lf 1990885) (lf 1990885)) (lf 141304359002353) (lf 8855247882485865283600))) (node (node (node (lf 7453250302387237781643) (lf 123159530799148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953559221) (lf 140754334384208) (lf 12953559221) (lf 12953559221)) (lf 9150634525732254580904) (lf 3522875)) (node (node (lf 1843345) (lf 8855401031261475225664) (lf 1843345) (lf 1843345)) (node (lf 44535120453641) (lf 9395699724) (lf 44535120453641) (lf 44535120453641)) (lf 141303419363561) (lf 1116982327450206224)) (node (node (lf 127554691580068) (lf 138004682096648) (lf 127554691580068) (lf 127554691580068)) (node (lf 134154714497220) (lf 13959299128) (lf 134154714497220) (lf 134154714497220)) (lf 9372063017957968363702) (lf 1144019869408149568)) (node (node (lf 103366241173668) (lf 1130534359494672422) (lf 103366241173668) (lf 103366241173668)) (node (lf 7047258181) (lf 1153056760912593012) (lf 7047258181) (lf 7047258181)) (lf 141303956119745) (lf 123158993698832)))) (node (node (node (node (lf 1138823) (lf 6715425583125804515368) (lf 1138823) (lf 1138823)) (node (lf 135252682399922) (lf 16846323828) (lf 135252682399922) (lf 135252682399922)) (lf 7986815079) (lf 3260681)) (node (node (lf 3154255887) (lf 1117015864568119342) (lf 3154255887) (lf 3154255887)) (node (lf 12819292335) (lf 107756703105032) (lf 12819292335) (lf 12819292335)) (lf 132507057823917) (lf 3318163)) (node (node (lf 99517145063557) (lf 9150666034429723279432) (lf 99517145063557) (lf 99517145063557)) (node (lf 13758980235) (lf 17181032462) (lf 13758980235) (lf 13758980235)) (lf 9224480056519836713138) (lf 116559776604204)) (node (node (lf 11068532865973856059404) (lf 16845488142) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16711852233) (lf 130857453863016) (lf 16711852233) (lf 16711852233)) (lf 17249018101) (lf 131956429054064))) (node (node (node (lf 4630814725) (lf 123158993895464) (lf 4630814725) (lf 4630814725)) (node (lf 499755) (lf 1130512371275055172) (lf 499755) (lf 499755)) (lf 16577781927) (lf 3440927)) (node (node (lf 44531361898509) (lf 7379562420672666271798) (lf 44531361898509) (lf 44531361898509)) (node (lf 1630403) (lf 108856349229064) (lf 1630403) (lf 1630403)) (lf 69826572574767) (lf 3482023)) (node (node (lf 100617059377319) (lf 138555109834872) (lf 100617059377319) (lf 100617059377319)) (node (lf 7449665551) (lf 1044942872669356054) (lf 7449665551) (lf 7449665551)) (lf 139104664461493) (lf 138550143377454)) (node (node (lf 855780147877691534) (lf 16844783638) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1126021966727823514) (lf 1107999865461932088) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 210015244697662) (lf 7895963147455695224848))) (node (node (node (lf 13356032135) (lf 7896026213243641315372) (lf 13356032135) (lf 13356032135)) (node (lf 2056371) (lf 1130537660177088582) (lf 2056371) (lf 2056371)) (lf 128108608430249) (lf 3506477)) (node (node (lf 3691175955) (lf 1144037462869262390) (lf 3691175955) (lf 3691175955)) (node (lf 5839069255) (lf 1107999865461932040) (lf 5839069255) (lf 5839069255)) (lf 1974385) (lf 3539327)) (node (node (lf 57727112241189) (lf 16844505096) (lf 57727112241189) (lf 57727112241189)) (node (lf 132506252353681) (lf 140748494667812) (lf 132506252353681) (lf 132506252353681)) (lf 140204444672231) (lf 123158390030390)) (node (node (lf 64325255864371) (lf 1130537657895387172) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990887) (lf 1153035867104346182) (lf 1990887) (lf 1990887)) (lf 141304358969569) (lf 9150404794865009737744))) (node (node (node (lf 3020038157) (lf 1080987067414872108) (lf 3020038157) (lf 3020038157)) (node (lf 16980091061) (lf 140754334580840) (lf 16980091061) (lf 16980091061)) (lf 16040960235) (lf 3440961)) (node (node (lf 319523) (lf 1080987068757049408) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 127552744914956) (lf 57729259970569) (lf 57729259970569)) (lf 132507057856721) (lf 819747494782369827)) (node (node (lf 1400875) (lf 698136016963354636) (lf 1400875) (lf 1400875)) (node (lf 1540295949585793046) (lf 16509747256) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 9372058511608756486326) (lf 123158725681224)) (node (node (lf 1098981675319574692) (lf 140754334040102) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 7852564549) (lf 9482770506746634698944) (lf 1080980468466057232)))) (node (node (node (node (lf 1335435) (lf 1135006073418580008) (lf 1335435) (lf 1335435)) (node (lf 35737953558581) (lf 2097403) (lf 35737953558581) (lf 35737953558581)) (lf 7449927719) (lf 3195149)) (node (node (lf 122887) (lf 9150404814656219037748) (lf 122887) (lf 122887)) (node (lf 1441187619047702584) (lf 11006148616) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 139104127590605) (lf 3342691)) (node (node (lf 125906229436549) (lf 131955624083568) (lf 125906229436549) (lf 125906229436549)) (node (lf 130306155323589) (lf 1107963581578018830) (lf 130306155323589) (lf 130306155323589)) (lf 13724918087124272316468) (lf 123158389948460)) (node (node (lf 1062952877763674276) (lf 16844783636) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 2040033) (lf 17181802604) (lf 2040033) (lf 2040033)) (lf 2072827) (lf 136354475212867))) (node (node (node (lf 107763146522757) (lf 9371909852132142661672) (lf 107763146522757) (lf 107763146522757)) (node (lf 1414164371881738282) (lf 1130531062973005892) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 66528037642313) (lf 3195173)) (node (node (lf 1225023080250851340) (lf 9371810780636921724982) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1459205866317692932) (lf 135247849521160) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 132507192090799) (lf 3424633)) (node (node (lf 127005875314855) (lf 1144037465016746070) (lf 127005875314855) (lf 127005875314855)) (node (lf 1504262754050555918) (lf 140753058463766) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 9298276040563618513076) (lf 123157382332451)) (node (node (lf 1071961176664227982) (lf 127553751547926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 17248821457) (lf 8560181070686570725444) (lf 17248821457) (lf 17248821457)) (lf 141304358953183) (lf 1008900884195016720))) (node (node (node (lf 9740205138888510980100) (lf 1008911881190506540) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9224227824150015983770) (lf 140754334302278) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 128108474212521) (lf 3375413)) (node (node (lf 1269907) (lf 954873085050814528) (lf 1269907) (lf 1269907)) (node (lf 1035937878814244998) (lf 1099008059235991560) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 62129722695761) (lf 819744752043212816)) (node (node (lf 31338833158153) (lf 2056200) (lf 31338833158153) (lf 31338833158153)) (node (lf 1080987069898621072) (lf 114360350015526) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 136905775308983) (lf 1144021519950659638)) (node (node (lf 64325255864357) (lf 1130511269750145062) (lf 64325255864357) (lf 64325255864357)) (node (lf 1925315) (lf 9076870049835984470086) (lf 1925315) (lf 1925315)) (lf 141304358772929) (lf 1135012668877832208))) (node (node (node (lf 112709673787531) (lf 1008905284254859310) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362592303) (lf 1108016360619688046) (lf 4362592303) (lf 4362592303)) (lf 1941613) (lf 3547567)) (node (node (lf 1368227) (lf 9150666030031676768320) (lf 1368227) (lf 1368227)) (node (lf 114912455614661) (lf 17181016076) (lf 114912455614661) (lf 114912455614661)) (lf 1153054011731837160) (lf 123156577935400)) (node (node (lf 11745468587) (lf 10403020812) (lf 11745468587) (lf 11745468587)) (node (lf 135804116164807) (lf 127556503011396) (lf 135804116164807) (lf 135804116164807)) (lf 66528440295481) (lf 15034056771)) (node (node (lf 31339772698647) (lf 16845930564) (lf 31339772698647) (lf 31339772698647)) (lf 16443580645) (lf 3187075) (lf 1117015862554853392)))) (node (node (node (node (lf 872488965) (lf 1135007172930224168) (lf 872488965) (lf 872488965)) (node (lf 66524816023607) (lf 127553751547960) (lf 66524816023607) (lf 66524816023607)) (lf 16040927463) (lf 3457297)) (node (node (lf 783705509597364358) (lf 1008916279773954100) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 175926223028280) (lf 458760) (lf 175926223028280) (lf 175926223028280)) (lf 9298240007368016167116) (lf 3309929)) (node (node (lf 8412526037914533249156) (lf 136354475901048) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1062963875027697860) (lf 458772) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 139104664576181) (lf 810743601377476654)) (node (node (lf 1433647) (lf 138004682096660) (lf 1433647) (lf 1433647)) (node (lf 1827019) (lf 1044942872669356088) (lf 1827019) (lf 1827019)) (lf 141304224719085) (lf 16913268931))) (node (node (node (lf 2617319431) (lf 1144037461929738280) (lf 2617319431) (lf 2617319431)) (node (lf 1548443) (lf 1107993270875504708) (lf 1548443) (lf 1548443)) (lf 108807751488355205487820840) (lf 3162407)) (node (node (lf 14026940559) (lf 123159530881078) (lf 14026940559) (lf 14026940559)) (node (lf 125907840344261) (lf 1062957271447273480) (lf 125907840344261) (lf 125907840344261)) (lf 140203773485231) (lf 3219847)) (node (node (lf 6715398561535624495238) (lf 138554573062256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965201) (lf 108862657576996) (lf 7583965201) (lf 7583965201)) (lf 2023543) (lf 1116991674574110772)) (node (node (lf 12282405043) (lf 138004682096662) (lf 12282405043) (lf 12282405043)) (node (lf 843877) (lf 8560226106682844512324) (lf 843877) (lf 843877)) (lf 9445881521099733975230) (lf 8855220860888101011472))) (node (node (node (lf 9740205152083120300036) (lf 8855337969871575646252) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 532541) (lf 1098992668690514000) (lf 532541) (lf 532541)) (lf 136904835670185) (lf 3178809)) (node (node (lf 19193643030) (lf 123158994092096) (lf 19193643030) (lf 19193643030)) (node (lf 44535120453701) (lf 1152999579327774732) (lf 44535120453701) (lf 44535120453701)) (lf 1657386792527921232) (lf 116559172468752)) (node (node (lf 10920940896786378440740) (lf 138001997414408) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14430134419) (lf 140748628885542) (lf 14430134419) (lf 14430134419)) (lf 140204310323383) (lf 123158390112320)) (node (node (lf 93091568025198314593337380) (lf 1044926383417786406) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8929278100447367282850) (lf 1153056758496673872) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304224686305) (lf 8855337954478412857360))) (node (node (node (lf 112711552868493) (lf 9371765740242601426990) (lf 112711552868493) (lf 112711552868493)) (node (lf 516151) (lf 140754334679156) (lf 516151) (lf 516151)) (lf 139104396091627) (lf 3342661)) (node (node (lf 29140078370853) (lf 1117004871196672072) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035271) (lf 9529638926) (lf 128107132035271) (lf 128107132035271)) (lf 1153054011597586640) (lf 1144006675268616232)) (node (node (lf 15772016811) (lf 891797947766325260) (lf 15772016811) (lf 15772016811)) (node (lf 14430150857) (lf 134153707094086) (lf 14430150857) (lf 14430150857)) (lf 1693419988130267192) (lf 139651668271230)) (node (node (lf 65424633159703) (lf 16846028880) (lf 65424633159703) (lf 65424633159703)) (lf 15906676933) (lf 3326211) (lf 1135039057157292048))))))
set_option maxRecDepth 524288 in
private def p21653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7221b0c2b306c1046607a81188b53165c2d442c7855a0b1a161c2ad058531a61488c689867013c6194c49855a312263bc319058d06761258245041904b620980ef18ee04b20ccc199047a067266bc429188917e61ff85f8980f0a3c60346478cd2191a65dc427197508ae0a9822a99ab054c2bb805f18ef31dc2214c9b885a326a669c02500b518a6314829699a303bc0964ccf84de095a65dc5b50ac932de0568058993f0ff465d4c358042016a15cc2a907ce0ae2354c46f0b6a130a350c04f18690de630986a108810dde1bc83768d47011464f454982a200fc20d85750a91198635f86a28c87010406281ff06d6190c65b46258d8a198411b460f8c4a1aa43074cc188463302666c5050ac930ae1fa846f09c2128a35ac0f71855152602f85030a921ad43234ccb84d20652164c2ad0591331e1e284c68bf30ab40198cc680bf03bc02f406b8d7e17e4035800499630f441e9801a8d070aac0ff8ca9196e32c43414cc9855e0fd401982fb198f0c741634cc187f233021bbc377075d06ae1578421060206aa31fc63f0d7a182c0004cc58986330e2a583de997b138465e46b58cd21ad20a2c0f70289320621182fb07f2119a02fc41b1901017623784a280030174000805e99830bec2304cbf85520ae265ec46f098d32ee282859f0a6932e60bf8256996f03bc20e812c994303bc0fb812d194218fa65ac2ab01de107409682d103e60da42b54ca18d7a182c02e422b83ee15e40ec822b194132ce003801508060d941644cb18d1e191215cc025057132be1f18442987b013c61e4cad8a0a100c1ef4c01855a3002655c1ff194132a620c836b05a1329e34f861180b6084e3478610842308441218212994b0fdc2c88466805703b40154ca38a6a070c29c4ca181de104c022812c85a70abc1694c9f81de03140fb812d0c87035432186a90c490b5e02682d683e3043c0f6c1f1047607b264ec69101bd30ae0278c2a99370dd41694c99860a0fe42304c978aa62c9229ec0f50062046229cc53d078e14e264ac4110885324e0b881a69923101c0904c8f80c6020a646c5050a6d2eb6147820a97570f7400d4b8797522eb42688baa8d4319a4350410581da009c0c38104970b1414646456d8b32165c2f645698ad20f3c2b646b9970a2e1c2688b828cef0a2c61c46678d9e08dc33b86668cbb1ae432e4c8d884e16d42b34c8b80c60212644c0d90109321e1ac850e990b018c0504b8997122e0a641c0f902f2006a640c1f9025931fe11f8251032931f607b842b07bd31ee265860a8d030b9c3404c7980b218de31b86bf0c1931de26586988d031a0402c86bd0c1531d617882e512bd2e2e0bb81ae9343289c0ea89a097132e242b98b8a8a170f7c2cd850b075d1a0615580ef0c7e1a04096854505a131ce18384608d6f107c23146038c061ada638c2a9057131be35e868098db0eb41904c6b81da0412283c59b0a0d197e15483e705d60ae2283c507075d00ae0ea83e90056041a115c22b0c7e1af432f408b8a621692043c0870012022a634c599076615842df4c6785060264070445988b20d0c27f4c658a5a14741ef4c638b2e14942d44c61851a17022d3c5970b4a169c28283fd07bd317e30685fb800a17ec2fc4c5d8b32152c2df839d0a1d316e14985c298b30fe41614b2987f605842324b2787d2041216dc03d00820b6c5944b25852216f216dc0b3007a00fc01c82af164a2c9c21882db070e311262ac42918a9315e2cf8324964b00fc62b803d1649315e01c843118ab0bf462241ab86ea0b62032c0650356027a629c1c704ad31460df820c989f09745f545c38b32170a626c29501d5312e15680f5006a006a624c407006a0b1a33ec68f0cf9311e35f86368c7b108c62246018c0218f2033c0d900cd0b5615782d4988b0abc16b4c43886206c261ec2af18793106085801a987f129c0da433386662ffe30286308d132ffc3444c3d88620b5a0a3c0f7028d30ee05580ea987305dc0da4c37855e0b6a61ac2af08620b6a619c0f70862051a618c269054d1ace2e785d10b8a23ca30cc6b30c311a1e36286868d4b1acc3524c2f985e24fc24a8872985f124424e886e985b165c2d3467b8d7e19ea615c43102891a2e362868a8c0b1814344464d8d821932346c6030d1930a633e868f0c75309e1348c168b7b16642de4c258cf61afc34d4c2381b20282610c46f094116b62a185ac983f05dc0d84c1d88421182235c177093604340cb446988d20f0c23545ad887216b2361c3cf07aa130a355c3c3078a130a2d6c4ad0b5a137436186c50d551ab630286ac8b5b12b42d64c1b842a092c0dc4c1981f203ec12b4c1782ee066a5f5c4ad17d5305611e81b09827165c138849d0b51304621c84dc981f181430f80b68c5319b4310c6c10c51181e3038620981b04241368194981719b432cc6c10cb1302615882b3075d301e0df8c02980b02445fe4c0382ee09b412b4c0188060b22265c6bd0c7d132626483cd0995029e0488bf6814b029400780a68d2719ac14c46758d9e0a64304c6090ce917de2fb869307812ffe35786ca8ca71abc3294bfd84f22fee14e80e117f319ac315c6c50c552fde2568bf5850e2fce2d88bf181c21a4636686338d2218ca5f7c6c50d852fb6136819697d709ec2d882a1853a0a7e36186c50cd508b6150822d053d2fa623a8251075d) (q (ReplayFast.packedGroup 6 0x83a17dc70305f608fc128819b075a035c12380d9140a25dc50489c90e16061c19282ad003603dc0d889d10e020684386c0a913190bee11f825103360eb406b80d9140a25dc38189c9030e1c2c1918325055a006c07b83d313a21c340a482fb020a27e431a841d0092132c095819f0152312e04c898c8e1b03dc4e883d307961bac0a78a0109d23482385c9c9030e1c2a381c977140a08fc128819b075a035c06c80f51896370400d832513ea052415783eb005227e4386806f1b8a31c433f89550c261c0a6e2c2e312a9370606b80d91b81370e06c80a91846067c0558d1498f731ec02c4dc1823a03d41e4801a9b7f09e414d470b81ae0364385870d00350bee62282fb02cd1c0e02080588e03035c06c87030e02006a045c26f011536f6097816a891b120424683de9b7705f40da4db9855a0ac418f4bcb891611fc1ef4bbf8a3e14bc1ef4191879e0f0c29d418d832208bc0c64acd977e2b341718bca80bb139402e4aaf85be0bb45574db7880a04826dac13102c506de09a8162836706dc12281b29b67124418f4db1825e08426d7c5d31b5312f46d44dad825e36ae0ce81b09b530a4c2e04da7853e16ba6d2c26b1859038e143854701c504fe025813e9b4712bc6d0c2870b61078e13080ff044e078a333c543037a199c2d740e381a616cc34880e2987f023461f4d9f9b36069a08dc401023536762a985be9b3718cc32a4d998a7e15f26cbc23d047208ec09781b10b6a08326cac11b080a10042d44d9382e2063a6c8c5cd097a325a6c7c45b02d936362ed8d8b8a4e16926c4c13b1759361e247848307bd35ce13d85ae9adb09c41d885c9052230b42df85c1090e35ca03dc2711ad901d603d80750035361608481629b0706fc0f54d8188722da26bfc3ff059135f629f82109af7048c1004d7984fe034c2a280e3040635de32e862e9aa712f414981b1009606d22bdc5430b5e354c2bd4d75814a2c2a6b9c4270b4d35c60e2835b018d35be0a68b588d77182435d4d6d8bbe357a6b5c4ad0b6135a62a085ae9acf0654200811e9acb10e426f4d638b3e065a6b0c04b0035357e2498c2c9abb12546adc07f03352fc61438bf10b5d356621682d29aaf12cc2d849398a86151c49c4d5583de092c0cb4d538c061b221b7c2cf06dd35462a385ae9a9f0a042a185ae9a9b10940a04d4b880a046a6a4c53f041d351e09781ae9a8b0fec08d4d3d87ee34f25e4c3f707f22f2231bcd0f0c6e0002667c53b0a6a06fc6674cf7809633da6a1c3e9004618343058c4709961a3c0838cfb04c205c432840a3835a028a6a0c63b04260b6e16d805a8ca3104c01f8cfb19a206f413e8650814702ec0514d3f81560292328c5f50ca2069a69ec41f09ce16342314d3b876216fa69cc04d19ad34de27484649a6b0e1c61b4d338cf60ae25f4c04b17d1346e0558d1a9a6300c408e4d2f8cd60a721bcc40706f134b601982c487ab101c01a82ca86e71044174802307d20dca1e2c3d5078a14ea65bc01f007632da16dc2db00010de601a82c886e70de402c437186e60dc41d746af85ee1aba695c3e718e134a61fc83050d5d349e00f80548d5f00cc3574d0182c234021f8c1d707e1349610980549a470fcc63842ff88460bfa68bc417003e02b468b43f187e2041a690c30508c9347e18684749a3b06fc1074d1b87720d5a68cc417007e02c468bc1a11a2b016463d812a85ff0bfc16b4d138862050a30ac61500e5344627583569a1f00b40ea8106808b01140fb8cd09a1b101408f4d0b837e0a3c1074d0987863112683c26d182d341603f83269a070fec08e4cd5883e3352680c42507f605140a1811f180e047267fc407023d33f6203811c99f7104c0aa812a99f3125427c4cf7835a10ac0a34be9835a2fa2612cc2519b933d634d867b0cbd33ce28c83de99e30a241534cef89aa2d1a676c1bf03cd33ae0e38c8699d305fc1ef4ce7883e0fd4270846299cb0fd42314ce387ee10842c1846299c314142c08cba99bf0f942bc844299bb00a432f4cdb8476082a66ac4e708c1111e210858319991116125820a877f111c1df8444996b0c3c0334c1b851e306a656c59106cd30966128ca0995319ec6384ca187ce110264fc3bb169931de22a8c738b16164428783de97d310ac0a14b2788620b62362c42305b11a060248cb48837106c34046c182a2328235fc41319a91af62ce8be88d5f0ab463b454983f2152234bc2ad19591a0e02486828d2b0aac654468f81da2c9a045c59701151a161fc8c72820f03b408342b785520ada15dc2a9057504a6077812885a30aac168412b81de04aa334c581193d17fe33485fe8c2719a430945fd8d1e17f2332c6af0d09192635786488c3f1abc30f45f58d8217d232dc6c50cb5185e35f8616800b1af400243c18d2e0f02331c695078108de33282368beb198c11b40058bea00122fec5fd000917fe2ff800499b310a416942d7855e0b5a648c0f51921321e2cd8c86820b0fb4082402b82b200aa630c59918c131661568c5896531094594406580960192063c0d7018d143e2cd850e8b7716642dd45bf8b3216fa2e0c5990b81050e07b8142828303dc0a0412181ea048208fc0f5023d046e07a811a823b03d408e413f81ee04fa162c2ad05890b2e15682ca88eb167423a45a58b2e16922d1c5970b4516862cb85a085b30abc16c41c981f6) (ReplayFast.packedGroup 6 0x21c0418033063d00060ae800094ef0e441ea49e5872a0e14169470b85ce1c2a431c42d05b121261f18155088102a602580a89013034c2a389c08f57280417489f88eff013c689476993a20554500472384be1c3613c869398ce18ac34945f798961eaa232c3f50026005412683a9083e17da077c0bf014901ae1fa8464808b000c4bb8045131a02b44aa404580720134025895513f227444d5841d01de0aac00f899513e203140a8804500d61902381c5c50b491bce1958988835706ac23046ed8a32143a1b9c30306e51b161fa823f08ca11a41e685910b26169424f4651803e00944be41ab847e06aa31ec023003e25ca280c41f09850fb6128824701b202a462182d680ab183402a405d87fe01721b9c36505850b6e0208372830b138c21386a880bb0c5c02e4107820e10ac21389e8820f29dc21789e481ab11bc63e402b93ea27f4013c3ff0309000e06a8a01000618e44aa400381aa280401383e907da00744bb800304a208fc01582dd12aa0bbc17882e913ea27f44fc8035062e06544e482c306ca18f4083863b042614041e684a5094613c42d2402b81aa2804013801d12ee255416d802b13e10fa61f383e913ea00d44e4464382260652015c60d188e19ec00e802b1a5627d2015c035139200ac4ca43ed804e000c1ff8401006d009e06c80d707da006c15789f9004e0354500800303de27d4170895500820f9c4bb802918e219fc309863901b232dc02c8703131918e60ae89f087db000c01381ef13ea0354500897704a208fc07a819507da0bbc4aa43ed940203d44e480f713a2053c0b386f10dd601bc36883450de50e0606b80d907b62eaa0f7c3ff0606061618b82c6804f035450089770006094406b823f01b227f41f6801b01ea03dc1e583d9032a27244e8802707d2104c0a7863903de0e04220869b0d321a7c62384cb042631ac0838185030618f46bf82f912aa27e41948cb70ca118f61b2899503b628321c0c2f112a907be00180d51402036406b83ed00360f2c1ec823f04a203d40ca80f713a2104c4e4814f0c7227f417d824d099e128450a859f141a18f416e82e5086e0b244fc82d9132a07bc1c081db0e7d18f64fe8a0109aa03d44e480f713a2053c4bb802712aa059c059803f0da20164061808d1a8518e64fe8977075a27d419082eb184a133c25143ed93fa035450083ad055a0abc4fa832105d60c2c3b440d5875a035c06c80d507da006c1568639064228541dd87788c73036406b80d507da006c17d800309de0abc4fc82ad13ea0f5c1fa8251047e091c12683090c6a34942c9858b0b4a28444f884a1032a2ca46e289d1041a07e43a343ed81aa0bec00183f504a208fc07a83d9032a0fb427783090c6a12840d5cd2503550fb611f825101ea06541ec80f701aa000c1fa8977075a0e8c12389fd07da0c8425184ed09c228240d885c10e4612cc3bf43ed81ea272401380f713a208fc1268307132a0b241b28a0d03de076c382806f07da1bb430cc14b13e10fb607b89d102920fb44aa42fb81ae036465840d592aa03540a4800b001a000c30c89fd05f60c044fc82ff083e0ca450442ff87ea09341d48329141211bc6398ce685f7255417f89f50006035430c89fd05da25dc0598c6d02920fd43ec80c305f6094412380d9083e10940d880a88c3305241fa84ef06121194307c9f1084a05444e840d585fe27d44bb8251048e035420f8425084628244e881b113f2255402480d905c6345c386446786020c2415bc9f9065227f206ac2ff13ea0074001897701aa183c16e8301061227e44fe8955008202cc02c860d0cf60ada06ac995003a000c1fa8977141218644aa86bd0c6a27f4059832913f20c0423380d502c2274231ac3f509de0c242304619806e0bfe00183f5006a27244aa8105060e0bfc02b86bd08c1183e005800d07ea09341d485f789c211bc2308c7708c90fb601f80d513f21074173832b1b8626320d5c5930b49035601f86c5035626ac1b48a11018a37040ff860f01a90bfe4ca8955084a108c21089d10c8627e217dc46500af13b450a400385f6015c4fa803513922554001810582ae27c2001c23f04a2066c17d8a0512ee015c4fa80351392061c4aa801d020a18e431d861904260bfc50083ed13fa02cc1788073000601621f6ca011392041431d821312aa0c0c1f6850113f20ba42fb450185ae18f21f6ca0113920414623869b0c6a132c0c383ed12aa0e8c123840b0a020ba44fc8c55086210b450489d102ce28442e184d1007e33444048543087d14064e485f712a90bfe01a89c9140a25dc082863b042626544aa801d0016003442482ff0a0227e4212842113a2190e5088643135521261838977140a27240c38995047e09440cd83ad049a0c8c62c8365141a07bc0ed88488a030fe44e48a05020a18ec109863507da03b417f89f90a0213a464c86bd8b262852280c2ab140a0eb41d183a90d7a28241ef846d082a140217fc2ff0c7b26ac4c680ad1b8117de6a0810480af25dc50282fb07d617dc4aa801d00ae0b7417782e30c7a280202bcc710cfe184c037805710b300f44d545f7875a0ad4192823f04a2066c4aa85f710b2218c17782e30706280436289f88c7b18f44fc4dc1807a0152692c3f70b221182690cd250c751c2e16e82f11a72292a2fbc39110c5140628085f68e0702ac050470186ea))) (q (ReplayFast.packedGroup 6 0x4e650280d90156020c09c8c2903dd107620e805889cb2814262c60d0cf607ba20ec0d701b200e401f801b131602ec368441b820e0abc62182db0002015c06c808919120604055841b0d1e18ec1098059007e00ec05d898a8837281406c80890326272216dc001003e2812083c00100ae281406c89f90082041c00f80590c1a19ec623813903de022401983e918e227d20f7c31b063a27f432f89f48273015c502818103261a3c4e4401f81b2007a083ca0501b202ac083801d004a021418e89f4820f02ac02b8a0501b2041c0428c9901060c744fe8181032627d432f89c90cfe180434741078156015c019803107d227d44e48107010e0604347863b0cfa31c2083c03313ea104402b8a05063627f467a833f194103b60038c22817b0c6c18e8a30803f007400f407380960adc02ec0bd1845007e012802313ea272418e81930111000600180010096274400f84c50f56280409c8413000600e4003804500ae281402c860b0426132c34f8cfb00ba0adc25881ef194227d202ec0030072104c02289bd0d82288a00fc4c50f56000402e8a0508de000c02584c50072011402b82db00e625fc4ec89b3003e016430584cb19f632ac0cf8c7714a101ce02b8045000600e4262800100962814237805d01da0b6c0038411020e25c40398974820f015c00f80590c1a182c2658c6f020e269c67d819f01dd041e502846f0d2a041c67d819f18ee34cc0f78a3e820f129c502810713d21aa44f642db9496260c4ef89b7003e1074341805914d6182c6398c7681db0174502846f0006000402584c500ae0b6c20d80ed1496277c4db868318ee29aa076c4c500020b6c02280570c7e015c262800100ba0b6c20d8a0508de000c0258c7701da27644d98cab14a103b60018001009600e4022805701da007c271c0590c1631bc4d586951421106e001804b0072067c2718a4b13b2106c67d44e3800600e402284e31306277c00f841d1a29138e00180390bee106e022863e85b71c2c52c82e9148d0176502846f0006000402584c50072001c02284e509c60b6c20d8a5500ba067c4ac8057000600e426280010096133c52a8617130625d4076841119f6141426589850d320f942204617800600040258039008a015c00f80590c16132c50085f799f6274220dc0030002012c2628013002a015c502848d07be0ffc200830b0f56059c41242db940a13942678057084e0b6c525897f13b226cc5238a51003e0bc463d8caa85b7015c50280ed003e0b6c31c89df136e1a0c53542db85d20164305821318de1a7c1df82db134e26d420d89c085b7102c34a89e90d8228a2076c98312e225d44c382e90d05017650284e30006000402584c50072011452a805d003e260c4b8897505d21044039c6c112f50176022800300721314000804b140a138c52a800700ba18e44ef89b7083a1b0450f405d879e281427184cf08de000c01c804500ae0e8c12382e908220164109869f099a11042df83e50a0a29f2000c4c513f2017426280030072001c022805714020ba40768001003e0164306860b042619ec30b8c6f0d3e26340018a050802001c022806106560cbc16d89b5137a11bc21584e5098e04c408e818100e50b6e01c80130d2a34ac16d8123020e104402b8a0514622974531846f0d2e297c66f8a1c85b7048c0838007140a07bc51d8a3f09ca1aa4521400185d228144b780010c1a19ec195898103de1944695897c800300044bd4139803e25da076c05100050176262800304a2091c3d589f900ba06bc09d813114020aac02280030072015c31e80590c1631bc20882d101da26244b989a500c2034406986ef000903b602280030072015c02c860b18de104416882ab0c1a03b44c689771356018406885fa80bb000c02e8167027201142628a010bee015c502846f098e133c27282db0de62d024acc2e90c7318e41738a5880bb131402e85f68c730ba417181ef146917de4fc898d065e282202ec4c50bee18f463f80030072011402b8a0500ba1eac50089f500b20f9c654860c8bef011402b80c30bed13162628003009e18e4123804d04a206bc0038057140a183c4b1895913a1258e17b802692b3282431e80030072011409586450426016420bca0105de27d2095c417025606860d0898c8c73091c001804d04a2013c0d7803900ae2814262860f090628244fa89d1131a28044bb82ef1a2d120e17b84828c1f11bc21484e5098d13161238003009a094402781af0026015c50289d1131a28044bb89ab13fa104c00f82f11a3232dc504860d0c16084c23784290cf6132c34f8cdd195627d45088697141a0f9422084cf098a16d450a4483862e312202bca0500ae04164aa86391401015e0a483f5020a03d44a88003002a015c210848308de13846628ce6890728240a4810512a22554001806b009e27e4025832f1319015e4aa860f00ad01ae4e8815113e1015e082814912a2000c0038d0307ea0054035805708c501ae07a83f5049a0ea42c8850f07be120c1cc806a92a300c4658410592aa04144e4461993a218644e447698ed2258c4a8815312b132c620081930239326618d8c8898f3035c06c83d707b2006a63bc427098d31ce0cf84cb02550dce201837298db094411f80d9010a021c018819698970d9429d4c4381ae036407b804f003530961f9802f18f231aa5d5c3ad01b2) (q (ReplayFast.packedGroup 6 0x25fa4f4c0a51605277e0478b0e93b31c4c33549d1821e079a254c1bb065d05d60ba84a9034d27162cf81ec93830cfc05b405380a602d24dec5990b2e251a4dbc491185926d624a8196936720f40928890935709e430b496392c619aa4d3cd49070126960c480fd03d9266607d8694932b368461f80e0931702340da49898b3a05ec12b452984da045429481e8930f0e0c49b49858ca606a24c1c08f11192606070833d12ff303c318497d81a625ee14b897797f2037a4bac0d70382300a4b9c11303d925c6581813f16a925be047828301c1258e31586169093258c424883a92c708a410e88ca92b30d0c67c48598a6a07aa424c21f1035209612581b08f5711746de478f81222fea3bfc62b1a5d1c4e3158c668e170f0c66346f382de095a377c24b047a094432246c58c76092c11e81ea8d83070c28746bd8e261c5c1ef46af8f1e1e4c1ef46a9864a0c0c19146958382006a347c26d180630640e183de8d03319c1418d9e8c1f157c307463b836218ec0da467d875a2eac1914651852616642af855b0c8b306467482568c7f00c4681463d814a0244587463b8096051231cc38311c918de0e182568c6b023c07040dd81a6037230bc09101c1184626083de8c1f156c1ef460182f6347a2fbc27901c116be25f8d1e8af7081c0f3455588ba1312272c0d301bd10260df831a857f0afc20444e387be131c09e820c898f15342aa83de898b04240b644bb84da045425bc177032d119e25b84bb07bd1196140857a848f0a2c123405f8b1e017a209c413109110761408d5088370fd45e44417855e326a1f9c0470d290fbe01a8cfc87db013c59343e9806a32421d2c293098204cc60f4381850e16ba197c26f0a6207aa18dc12f17590c4e1d2836685ff0ec414885be85f7097414b42db8c562fbc06f81fb0b5d0ade2ea8c60848f30541534237811a0382118c28f1a8d081e125823b0212065a102c1b1036a018c6b041f584da35520f7c495033506ae05b861b034318ac0704139893a30b2096c293097a16f2095c54f1985041e13a8171052e08dc0fa81a281df0c4c1d740bd87fa0352051c2070462081202ec0d701b20172039c3750ad1017e2cf8057876e17aa01dc1f7025900ae29285a4804f0c5c24f40018002255200fc49501090076025809e8003281400083f5003e282420f801d09c2118423783a3048e130c2c585930b7d007e013801f056d007601389fd140a007400f89f90056000402b830713ea009401d842100be0bea01dc03b00020c1c4fa8025004e281400e801f13f200ac05e807301de004c00a8a0507ea015c11f846f09c21aa41ef85a70a0a1284506818103260fbc4e48c71185231aa039c001017a162c01d830713ea009401389fd140a007400f89f90056010402b8381020e016430584cb18de1a044e8807306562632039c01f014601cc50440a381b2028a083c13913f902f6013801f017a03be15b8a08817b015c00f89f9140a0074015802713fa000405e846f09c20cac26381ad131902f605e8a1080bf284402f80b1131a012c05ec9d10d0626aa02fc04109c500ee000830713ea009401389fd140a007400f89f9005601041fa8057075a094411f8003008a0c8400a801300b2119c306860b141219ec265846f083e30ac63883df05fe06541f78161141a27c44e8850500be2842013c00106122814000801d004e27d401284ef003e27e4015804100ae0944123803b0636000c02280590c1a19ec2328d23141227241978b29131a06c4077403b940a000427783b906a1009e182802680570b7417182e70055007e00f82dd00760134157801d1886274401f800100ae28142328a090256191410980bd008a349c4bb40bd85ba0abc62180d9199227d417689fd09de0c6c36280890326058a00fc03b009a263412382af003a310c12881af13a200fc000842300ae281400f89771a2e02f200fc03b048e0abc00e8c4304a201340d789d1007e00042118a0500ae007c02d860b099604ac05eccbd141100ee157801d1886274401f80010846015c50280d701b2000c00d8c79003e332407a89f5139200ec02d860d0cf6348a01dc3f505ba0bb44fe84ef063606ac24f401d800228140038003006627d400e82e305da27e44fe84230d7a18d200ec0070006265401889c9006627d400e805713e2216401d86110c7500ee1f98d0e80032814000803b05ba17e420b403b8076280202ec0f50062006a01dc001140a0364083803b00ba00740128023004202f44cc80890342064c5a0405d8002041c01d805d140a27d44fe81a187fe1aba02ec03b0002015c50280d900ba001c01c89fd0636326404480ab0302064c0f7405d80ba00ec08381a100ae2814128824713a227f401f84130c1e370c0d741a180ba00ec08382af0002015c1288247036227444fe8a09007e0b6c018816705fa0fb40d0880a85b7281418d805701ae036464c801b011202ac07a818103df30944e4405d820e0004027803b00ba31544fe405d809e0abc621803104a2091c02e81b502da1dfa02ec05d13f900ee000803b000e00cc09c803100ae27244fa83e9132a18dc4f84139815602c4642898c80770b6c08382af0002015c5028c43083604e401d81ef098a01620f7c0d701b200e401f801b01ea271201dc00105b6106c09c8107055e310c02b80fd02ce139402c803b0839) (ReplayFast.packedGroup 6 0x172c4498c9d1963029c4464ca995fe022c4444c9d982a2bfc13785e10b49326e091820c993311740b54aff94a22bfa644c2851aad31ce037817103112bfe57f88f2934b099432589a498bf18b431a424384ce090c60acc15187509f613e8285119d305657f8c1518be31cc2e5817104ce023c4c48c88992312c43404c898c960994037818f18f311dc6164c7398be14c41338c73124e292c4964c738bc226dc48a4c5f8a6222224e0c0911381310e1438616982b14c400e886695ff2bfc00e8891011e24fc5008bf38286186c4e04b598286189a587cc5f00b5297e1418a5e95ff099c4488b0705060244587828916b205c4502863502462bfa587c267119a024458782a70bca2d764a38c0f12852c3e05580a501220a8c5874b59803a21ca583c28d0baa0a9a57fcd9b034529761fe83f709e9014e4858053140301bc43949bd80de21d24c6c4b90b79120625a848093130a0c0d0498581662a2a4c1c06f15b51a9620f8c1487ab0f545a18d6f154d0f561ea815502b62ce234ec6a50d39079612581e5032d07d631a86330d9a355a00ecc3b03ea00741368983054e04244e2857b821209b42bd4983821229723c9caab16ba05345a643d5952e053c54d42cb85960f540198194827f0f441eb84c2803b07d4136801d05160a9c2e585e1027e1bce63c883e827f07d400e817704da0a2c15385e10bba165c4c181bf180e000423b819701ea0454379813f027626f43cc8793087228024c1c1f5003a05dc136828b054e2c1c2e585e10bba165c05589831312070c4c6898508560514007801518e603546838197010a079460949858cee02344c28b5915fe2eae5f8854318ed2d665ac8944930b261463b822116b32fdc49e4b0784da044c6b18972931b05dc212898d0c7526260bb8c1f13122634531894515ff36044a0498d84da1adc6738115032d26265318985928a0884467498382ee09b412b800108ee065c08a86f3027e0412379cc1f0d6e1da200ec1f504da007414683c78b960a9a0a1c62b12dd04fe2128bf280cb1094231401d827e0f1c00e880d107e292c41c401d827e0f1c0fa826d130617741518bab037e007444987a30f4e25144a0808f087228145ac8143130a012c0f4898d160d00760df81f50b2e09b40558287140a048c4c4808f0c6a007431882570ca60194379498981ee06fc395888d111e10e45ac89851826221a4c2c52f04da2efc2318a011311260e09c82a7051222ea1e3c1f504da178404582a7051222fa09fc1f503e604fc57f81418bc2124c6d2413f83e60f1c0918141027e109462143c783e607d46448c9119322614110854316de2fc44c1843916d210841e385669933224c5fd8944930b09fc49e888f024a2612648c1f504da149c2ee8243854e090c0f54c8984da17846af4c7f894e368252ec26d14b931ee4658541118531e6053883898ef029c4644ac585c22b12639c007001e09b408a8197032a126c0424a63850e298a635c2811ad5007e00f819496b310bc1074b0596b2057454d4a8995122b6c0598b048de7263c37981a297e7118c1368bf2960f2a245838b0298c3255c4f9815d1405310e0488c42988f2a2454180af1549310e5448971160f05745834c3f88960f7a615c9f313a605444ab4c25812234fc5814c158842170a593c5e50ba22c9a607c54317e12fee092822116a92fce08a83f703d12f265168a6f02ba25b25d5cb2710f50d861b083ae883b0a1c20e80d319392c9e46488cf14970a0c5254aff901a20e440d883f04fa292a1e3c3c708c529f61c488e4931b04542314985811e18d425789850c6107d63cf879b14a223cc13681f5037e0a241538a7d131a04ec09e89bd0b3209542cd859d0a520f7c25d85ea937b02ac603897501b20004022801b08ee0204636498d85122244047898d1a922fc24c6c0ab1122023c00e8283024626f412b816f03461954319896e803b036400e898c94fb07d40df8a5111e62966144820a940b06fc10541f5940a2944479826d14b20a2c15381f50ba217944a3893f14fa19dc0468bf694fb2334502827f14a223cc52c828b04da0a9c0fa85d1128e129c535cda10d9a18cc30b4a6382ee06bc60f808d094e2fca0faca5111e6281452c88cd128607d4531894683eb233441e8943044209b414582a702ee1e7c2ea893f087227c45b481f50c7610940d841f58b32285469e8ce7022a07d252cc8cd04fe20f444889b3011e29644b88221128617442f28a5f928e292c49f4a5996ba04fc5874a05821209b467688cd14be2814535810914b129ae4a3894314c7150c0488bf0940b297c0848a5111e61e7c13680ab0b32175449f816302da109450281770262065c606847707ea000450a8c850ced28164668891028e2814047804b15fe07ec58685b509622c22502c891028e023c5024a5f82122944479826d054e297612181e694b305b42c681ec94a30a5461d4a4b895e18d43488da0942b0a4c50a4a23919222e421b88ca8977123c25d4529837e14a4603859b144526ce4d988cc948f15842e14a3f895e367a51dcbef070128d629f83809463149c514c26f1b05288e0df8c07051e167427144818902347a50fc109033128762608c5a942b130425f868e941b09bc0f54a098522154c1074a0580962c0a4fec495033127e61c9892a93db0cfc4f649f582de06224f6c6170122)))) (q (q (ReplayFast.packedGroup 6 0x18b40e885f49a67036c0e8818897e702ac075893f14021acc6aa8d5114022fcc448828b025e34ca6aac93f128e2fcc4488d471aa331fc4664bf3811e2fca6a4c45f02d5351e147812f1a8618cc36683811b4214fc2538daa9a87349c0468d419a3208c2699cd0f104b36c418d85b51049348e0d88d1984960c6a687c289054e08ec18d4b5d838a0c6a17dc27705f50d6e1ad83590391262e04682308bff14fc6bd45b38192032c2ff4201840216cc09184a7048d1ace05580eb098f014c41e4495827606ba0a1c1c504ad014e0a1898b003a014c24a82a5115624fc2638b5d044e343c4a144c7927e00744558289052a131c3598943044e10e45b48d0d07ea339c0328c1e9a1b05dc60b819719eb00c465bc3fb023d131e3cf879b128e17ac531813b027a24844958b27182e122424d84c707be146e0e3851b190d2c9e04080791ae2006a24ac01d1156262c14482a704d221cc500845981fe063657b853d1699014e055814313160a2400e88ab00a60a942f28cf51286089c5ae8177124212546748c1680a700744558289054e09a45ae8227128602440298d271b22251a029c01d115621cc07f8a010c5a18c4326861f031a014c490847708b1297e4568227128906a607e81de834b06a411981a4828700740a18b2713160a2414a801d04d20a9c455889114be1acc65b89429a070e0c4964cb7844e3092639c0a71125050e455889110e6098c63981430c952c9e612863d0bca2c9a31ec0ab0c7931ce07f8c72964f00744d9c8ab044e250a4c5c83d015603ac4c5801d04d222ac466821916b9262e41e8c3b164e26cc00e82951156233410c8b5d131624fc13f8cc50d66250c30b8c7f067e18c403486ad196e305a662cd03127d262e2ea85e513152d764558873140203fc662498b919a05dc1458b5d19ea262a65bc4771ac92656143899489cb09fc2724b27815603ac4d98c25003a32dc44a887b164e089c4654cb7803a08641108877115217442f28cb6936720f405589b301d533fe1c988e2936734fc4d94035806a33fa4d9c01d1156233410c89b31a1a2242101c0d3040635dc06f4d0d811e25c2605c2971816077a662cb3b0a7a2b9a65ec3f70a6d32de00e88ad1496229a64ec19b032e00c46864c77802e002c0424bab8062079a58ac33f10dd2be66b5886e9477288c4a28545126d288e2a18547126526f603788568d8b28ec335465195f22ac40568b148c2309740c545ad897e1842232c2750a86369c116401d803a30ea121c465128102e663b88ce803b090c145865104de0f1c12180b90812090c328826f0516346415385dd003a26f4251c0a708cb24f40488baa817302e423282430516194413781bf03d6167c1534465803a090c328826f051602e423281bf094616a428f852f140a011409e8cb900de1af2251c01d0ca209bc05c8465037e0cbc6918d190b5214bc57386c5150511960df8c9c83fb06fc19789148173007468c89bd1a82348c00e8d1904860a2c32884650b3e02e403785ac8173007432880ab0486331423b8ae71a860994251849701720e440f6846901fa2bbc0c68a2303fa192a05cc0b90d8b34cc41944a3803a090c0f6840109460f3423786c488cb348c00e8d190ca209bc2d48511197a32dc6a3806f10de214423288069a8f01bc6a14cbd8ca209bc00e82430516351c65e8ae69a8f194413785a90a5e0b6c00e8d1904860a2c4198cbd150634ce0a8815d15ca01945774cbd815632f40038c9d049632140a242db84de14c42d440b985b634cc05c808d06722a226a1c851100e088443849bd9282233c4de8c7e88cb10e423242db8c3622fc14382da9a83194413782431a7f0a2c1534d33816a186c698c62b1a4f0a1c0704d238ca217741378d8a9a33090c145865104de178415345ad90de21d4428880710e20cfc2d6431386260c9254ec1531539345e13a82969a2b129c04681b2822f045c0f645b18cea16c2689c0f901ee06c2687c5d11a07029c4a34cfd8d5a136267dc3b30b8533e65b58b3b030e2b9a674c1b50362012c642411d83ce2bfc08e4c6b8c5631ac66488ce98d72fbc6358c768ca302ac32880ea9973167465c465199d206fc121828b04ce0a9c4fc865119ea17ac2da820e99eb129c5838a6b128d1946121828b04ce0a9c67489f919ea17ac2cc8cf904a21e7c0df8aff0ca2083a67cc1bf0516099c05581b1036a095c09d8c2299eb1e7c3cd81bf04860a2c1338a05027a24ac49081eb15fe14841ef848d19e929ae1438a6a99eb05fc68f4ce9803a33a44668a01127e31fe048833f12fe3322312c0a7127d07f65f78c7f04fe18ac5f780e103fa0234312816f036933a6121828b04ce0a9c2f28b07198d33166628cbc99bb092c0da4cc984fe185a0fec281070207f406f4cc781222d7446646378b3618da662c03103d9330e43a80a710dd05160a281b4997b323c041800f02fa36ec0a2c1af0856051265bc06f10e1311e13785270e052bb603788649513311c54480ad01622bb214fc29f1953097414e450783d62bfc2838534993b2bfc69881e6934f2fbc4d34c158522367257fc1e7080a07aa51fc171192126960478a3f0c69090e1218c3a84fb12442d4424395fe09bc60a8ca90486172c64e826500de05c44d281eb037606fc13e8624993b090c64e8ca9003a21bc57f85cb149621d2654caff1952) (q (ReplayFast.packedGroup 6 0x26266a5811b0b45077e28881de8f4709ac1448c568f3709ac01546a7829200e232bc877042e21ea285c42d0a15074e0b882610be9062e32685f503a6062a323c62d0c6217d432981bb1936068a29dc25f180904e61388138807300e461d453784e214642d2450997f2345a25bc10d033112ae0868164886b114c61f435b832a11bc18ec401093d0c56255843509b9090e1c1891882e70b0401b40b98c8e1a9a01cc039017205cc2e5828d186105ce05c8243007220f400e88ab0a120a346188269160e05cc49083a508d60c544a1821b11990c560bb8599003a250c49f892b062a011460b8257096e0d6c1c883671216118418b843706822ea218ac17713e224fc2cc8257096e0d6c1c88367062a242c2308319063a16e41a08b868a130a3461889890c4d090e01c828d0172090c2e58c308487131c01c80b90486142218ac3af062a0d9a284c26902e600744558943119a086c61244b78a1214da121c039017209a467885d5184a224449f808f096e090c0b78c9084870114448808f04d205cc4a1879f0f360a342cc801d0336065412b810d038e14dc12184891241090e055860f014a090c2ba8b0c896f0a0c03489ec848702ac0488d7482e70a342e882a6807300e461d40b592c60a6a01cc039017205cc41f8923051609a44a380b5119e315c00e88ad048606f469f85e11282098c24e8c13096e144407e81df18d6195a05ac94704d234fc2f0828b18ae00743d187a71246189c24e8c1308d61b0c29d8383016905ce05c803902ee00740b98b2718f720bc5acc271093a32746094b2782e620f258ac46511292c3e2a186c482e705cc61d49a5934a226c5238894934b2c3c52389a4961f23c410d88b29447071c10647a1825e0a3c5314627825e0a3c60f45b184f616c2312ca2318f5128e12f8bea83a3042c0b14173807202e40b982691a7e351c0e885e10945111e05388a683a3189c2f54173851609a462b81d10c4900e605580eb02e6248c0b980b918fe332400e88ad04c6224c1418271093a304c2888c8f0c5a196401c88cf048606f40ef80fd032e05bc2fa4039817231fc1388173003a22b44498283093a04e42f08941088e24b464786310ca6187c04787a30f4e1e943d084b10071111e5ac889283eb096c58a417399e602e463f801d03ea21dc4478263050e05cc4408963162905ce0a08cb0816b05cc108820f026a092c05a4173888e159409bc13702d502d6593819a8073098c0d3816f02e6066c0348b2701b602dc05a8039019603241a08b0e99e702e463f801d19e621dc14186350c5619ac68c889b04be0a7268cc01d04e2177409c88a099e702e463f8cf304e2221c24e8c63111133ce1318283199233cc687c77f0c6933ce46f8c7911c5332613885dd0272331e015891498ff31fc4a34c8f92de224a63fc89103eb0a0c0fa4c798a4a304a605c1bd042e302a62fc10b02d91a7634e847a985f03d407b8164973313245cc46b3985e1acc4494c578bba0a9a617c4b3095a22320e8c5e5054d063e0e2820e817302ac0e8818f017203ac13585cb1a7d02e605c8c3a97e734c43354b1584f6089414d4af58922168205cc0b910ea00744268263100e063c0e8826b05162bd44288d3f0bba21c4280c5430a012bd66a38874817302e461d4a47842e087c45449a5844a232a198c33f066126262da8db08de708945b8464f847a33a2320c45b02d5167e44d8beb114d1406140821b037a0e045f886670d9202340b7865d1af606ba0eac477025102e60e8864f0b96178405c86f2825314442d440b9815607440c7864f0172021c03785dd003a2b9c09488a1123e086c45d412995ce172c0948d47115904a60978ae503e6067c57080cb03b2075457a8ae30b3e0fa45788ae907d62a0c01f81290c8219ec15d40b98b96178400e80b9114e0ade05388ac8487233c10d8944817302ac00e806f056e17742e585e1017231fc12142b78b96178409782b715ce2b840ea81d913122b8c57a830f061a36dc00380a102d614040d9498983aa07645718af507d2315a15bc12f1a3208c415b8c8e8c9f063c0e8826b1a7d063e0e880ab031e193c43a898901d609ac5834989831e07443278875015626242e580ea931307440c78845015603ac43784b104d630b423b8c670c621ab458a84da8c9f2114141801d109a098c31a862b0cd62194525886f185e26242f0864e93133694327c29d10ad063e055818f01d5192e24b86078a461682289c291148d080661685a5090a125c679418f83a209ac0c785e1136e221c00e82011141063e037826503a209ac00e818f114e21dc04781710a2622b42e5898918f2192c6c94513850626920c7c201111a01bc13281d104d6144c2e58515046631e40c7864f0c0e270228ac06f13d9144e100888d00de2fcc44943c18a2614541e04bf3850e27b2500c42307bd1ace2588940840305c4141820118bd06a628881a8856f00c40b142478476083a104c5250b41080603782650c42193469985f483a302ac3598bf301d600744558a0103a20a2c10084bd0baa0adc2de8d0f076614fc466893504fe06f466480d30c5e197412382088403251c1438d47119a189c621801d115606f431786330cba1b3449583931286150c10d8200848f048c12346278bca331a0e8c87304ca0074455889102e2023c14189890c4e192c63380db0312) (ReplayFast.packedGroup 6 0x13341778956899b1ad426689648d6b03d41fd8878899b0b741dfca2102c2092412789b903fe278410581f702a2165c0b0881e83ff1ad438083ec82c307fc0b082dd187a276a0b0c4cd13f626a44ab81ff02c2052407a8431132210042028a0313ba0efa3a4c03d0add0efe4f98a0f135a15e401e8749077d2776503859d0b32133c26884c3141526a64fb84cd03fe03d44d449db899a27ea4e1c0250cbd26a620389a89363100450349a993f626462ce859b055e352a3abc4c309d625b2266c95703fe05843ab8a02835b16742cc842b099a130c0d689910656296c2758a6e8eaf07fc0a4859d0b36104417489a9055a101c6ce8c7d085e27cc4d88cdf138615dc3ab8a7a938732bc1df84cf1386009e2ce8597140e009c4ff49c389aa282a4d8c1ff1352367421782e90d3231bc50983f3135926a64fb8041029215bc306867b118d267e2cd8599085e15924a7c42d06ea1592463c3e705de32fa43fc3e307ca29c45308483149d21f62ce8253049216642148d39035e133243cc59d0b360abc5004757880e166c2cb83650a6a163c54047518b2e16642b880568e931a7c109856e8e8f35541bc46bf86ca14d2351c9dd13ae276c24189e2807f00fc35f456f85de334a01dc03f055e16742cd859901ea36741ef83e1080a1a8c3a3856f138629ec2bc803a8e8f166c2cc87468d47166c2cc86a30e8f15bc53646a38b3616641778a410adf0dd42b7458b85d20bbc517444d87c6134421f41ff849e0924105814907420e9c0b5858b03fe102c226844b083e108c1bd86a313d62a02351c249049e082c4f989fb04a609240d885990d4626a44f381fb06d61d1c46384af11891a8e35189ac8e8f21f443c854110fd1a8e0fc859906d6231c46286a3095a267a341ca570a932914171896c83ff03d41278249041605ac1fd858b0b3a166c1d083a71b3a0f7c157837b03fe16442c9845f0e8e1d5c3a88a570d060b8c4d88a19147a0dac2a4468392b6253c0fc836b0e9107fe0b583a1074e0abc1bd824f0492082c34187470eae07fc3a8c96b14a60b8c52041ff8b321d440fc81ff135d1d5e4a989db05c6275a341c2af049e0924105814905ba117434189eb13de0e841d382af06f6166454081f90ea31d5c3a485410ea127ae2cb8599077617aa341c9d5135e286c3418a2a8e8f0e841d382af06f6093c124820b0b321d1c3b587750a8e28ac4f581f71385162e2cd85990842162c2b34dab945a15dc5404da78852282a6d2c58914dd367e21384cc9b3b16742cd80f5055a101c1ef4d9b949a28dc17189649b270f9c1f28a3c9b1b179469f4c8d87ce0b8464a4583883e10ac0b3422f8b0632320d3c277053a08bc0d34a3f813228fa50ac5991429329e1378d8c9853087c68b4313804a05742088ca719410aee18988a6805f00bc1f88c290575168e13585a297e72fcc1164d918a4e34626c5c4911ac535fe24885c70b4135ee13585e1136d1e6e2ee879a9aef0a4c2de4d7581fe2d026b7c42305a5358e2ec82088ceb096c11286749ac3121468f4d33892e14b42d44d13850e35a2648c09919212e1669982ef05d22dca02fc4f100bd167e138859e81bb09fc06e45818b022e122d7c17f0b5d1956128800108ee08fc0cd41078caa041a102cd130409199e14086669aaf08e41074b57954a05345ab4cf387f233ca6aac36503d5354600780070105352e21883de9a672ddc1718b7c9a632a9c55082e1154532c6658836685b30f0c16c4d1984de16a2664c0f5199118ee12581bf0c7533f624982da99e700cc164497384da044c4b981e503cd332607c8196994711dc000435f8806328a063c35f018d051e225814699870fe416448e98a86151c474450797f232a20f2c26d03c90d861378bbf0b51070628381c1049e070c1b04c8f81ea323a658cc4903d901f603e801a99370f2c1ec84a4818f07040634c8f81ee058a63fc3ff058531ae148855b14452d562068440960b31ac5828b5498d731ac5538153153d31ae0aa815116d130fe0258a048d2b306434a825698630f3c1e1853490b307ac2828aff10b1309621984f88ad70f6c1e8856a932b2fbc3158177051e26525c3c44d026d19d613d86751ad12d3e27288a48d9733f43654b2787de046c29ec53d064d2c3663285a495f306f40e94a5f827608424dec22916e114ae111852a8b2b0fd41fe85948d4f04bc0ce8230898f2d542638b3a8013002400380a08c6b088c11388f08b3f126429185a28a5703fc59d44c7829a2a7a01cc0391875111e037827913d900e601c828d088e09ac15344478156111c0754459821e058a101c27f040502d607f882280a714ac0f54039803a1a9c01c88ad107e014c47a825b04f2088c05a40538072014c22c813912451166029826b00721a9c41f801d115a21d44c480ff169e2c3452f405380721a9c029883e807330ec0538038888f1a9c26340398072111c09c891c888f1a9c0298838850b0a1431a4039803a111c14a8039109a09742cf4313907203fc437418d9a96046c29e83e9062500e6223825b0d4e09ec14e866b17de007401c8af901fe01bc0c6444788b200742234459937a1a9c00e803908b21a9c6618039003a03fc263826b13122d3c11380a7127926f6353801d00722c9c22cc857137a1162593ccc3161b1a9c01c801d01fe131c135802b13121e8c5a78219117d))) (q (ReplayFast.packedGroup 6 0x1abc2318d80882b06b439e8263076e351c3cc828b0e7a14043a744138b961e7a0d6c1cb0359104635d857e87e706fc50442b3855e1dbc1c1878d059e2d9214ec9d905390ab615682b30a620d9a1f7c5f100710efe0de821b0a8a080a1d7c0e50dca00e41d783b78bba1e7a1d7c3c907a20abc156878507221dbc2308056875706fc52c438b86260e2c3b941ad81ca06b2158c2b1055a36ca1d3c33f0db90e861458b8a864302fc0d9431d8eea0cac1948bf486270c4c15782b1056607fc1dd83b505be295452b83ae86270ab41dd83b5148a290c60442d185de2b12166c2f115750af61c98784857303c407985f483ff0ee41dd83b514ca299c60441c184f60a6a0d6c6e5003a1cf20b0c5990762302202fc46f08e206d202bcb851a61014e2988d82808f312403f83ee807f2e0c0ac8b66807700ec41d893d0876242201dc03b107210dc413403b887210f44834029803a1ec2013c03b0732009c01d802902c200d41d5825504820e842cb803f057a070201fc02714ee00ee120802706f20d940b0843f006900a6013838707060de2013c03b004e013c2188d351879009e4fb8029007e009c4ab803b0d6a280c26b89c30cf61a6c02f403f93ee00ec35a8a0312ae009401d802906720c8401383e70cbe19fc33d86130d36011c0298057007e133c5aa4053808e014c4ab404780761ad44ab80f51406281c0aa84011322274a01fc2af0b3a166c07a84011b4e0f7a014c047005200fc4b286b512bd00fe01489ff008e00fc526804708f500fe01489ff0d6a0bf41df4029835a27fc014804712be16742cc896708521d5a014c0290077011c4fd4029835a27fc01483e305fa0b3417e8433004e0584124824f144a057401f81ff041626fc4f3881903f600ea01fc431085a279c01f8a78835b27fc01483e30866009c268840d13ee255c63084410d3e084c3a489ac80bf104c4e94029808e27ec35a8a03055e16742cd859901ea00a421483df098610042758a72805303d4014811f13622642014c02913ed014e3a489ba805300a41f382af004e16741d58255074203d45058a07081a10042218ca10a16133c2264029804e058434d867b140e25444bc80291a55011e029859d0b32017c023841f0986139c50b404780be011c19581611406263c5f4811f93a605544ab405f8652282a02bc59d0b2e0c72023c047064205842cb883080a727fc023c04700ae009c02f805312da28b41f2841119be1a6c33d811e80a7017c0298bc8823f32fc522405f80ae011c1f282b900a6009c1db811f0ae21624520805f12d6323434d867b197d047e1f285970b3217ac2678c610822110434d867b13ee32fc4ab405f945605744b540478572014c5368da50572014c5368a370b3609242cc824f00be0f0c2b2856706d226e41058965008e009c0128c6100b6182c63782d1082a06b4534405f8572014c5368057144214440b0859d0b36090412783a701ea07ac1b3899d023e0764006881307be2594217815113c1015e257859900ae0f9c1f1805e80af009c02b869b0d3e19ec1098313147a32fc4b44313804e0fcc189899b12ba10160208c348627009c63888c7005a253202bc411004e0c4c1f984410886133c2b88057148a268c0168c710cfe184c4b680410add0fce20882b9004e0fcc5158a19132e16140168c710cf231bc202899f135e0da402382d0880b27540aa895a87e705740a98953080a166c2cb896b0b0a14d41c1899e8627009c513831302ba25a2189c4410886133c2b8805714fd0ae625789f70572014c63084cf0832009c650869918de0fcc4d7802712ae133c02083128907165c630882a8573285c2578057090615c46c98053004e318464a869b0cf6255c15c89f6895f014c50144838b1e015a226c7511b5510fe12781ea80af165c2cc805680a70c2421f816107f611340138253049216640298b29036230ac4168829095e202a21fc16107f61134505405389e6285a013c2dd087e014c6248027090607bc2a4448389060b9c1718a328907258416f895c804f0b740298c49004e10fc4af8a2f05da292423dca5703df0edc0f7444d883e34da029c43f004e0b74029837906420ee434181ef8b2e16640f7432182c20eac1908951063d07be2c984f30bd5014e21f82dd02c20904127805308d207bc67a8d55087e058416e805308d207bc4a8802707560c7c279868283df05841d581ef07de0c84277832480a710fc0b083a700a600d465640538482093c02941ef84a609040f7443f887e009c16e81610482093c6cd8747006910fe01382dd02c2102c01a8379087e102e2c5895f05c22572203cc7512c20ba4524402792ae133438082dd05e2207c205802702ba05542038c3d13ad101e07a840713222752205c40b06f2058401a843f8482093c6aa440b8ae2166c2cc840b129e2902205c57714310b3643e804f18a9009e15782cd02c216741d58255074203d44fb83ef080e00d46ce83790302264428581cb081610a434e802714f20d9453a85030a2e1ac42658cab137d009e6ce840b080e11ec21f844d099e009a23dc16107de060434d86990cc2132c241846d09a211ea241c9ff07420abc07a859d07560954203850b09062e5465589ba8d3b1a8c4f3846d09a21a74226481f8e020b3416e859907c6207c519805f9b2628e402f8a44903f0de41b2887e8e03) (q (ReplayFast.packedGroup 6 0x12341338c1907a20a9c02383db0bd6035403f80c100ea1674185838f05950f6e145826707760a9a027cc8b001e0512023c17700be2fb4089858b0516300c103804f008e0f6a06ac01d0ff1013e0bb805f17da044c2c5828b12ea00c41028c03040e0f44074804f017634e406a404f851605dc2c58c071806017c10380e9035e051402780571215035600e87f50052182c29a835708762b3202fc113051605dc13386370b1625d4153819303da0ff402f807f01021224102848301aa107c2c183d50bf1017e089819303da0ff41e8828b093e017c05d83db87b603a400e43db81d21fe21e8c113051605dc13386370b16306415385e10bd212ec205801d0cee02ec3fc41138b16301c1458c0302ee099c1538c0d032a044c1e884e3028a023404d83bb07b61794583801d0ff61f2c60787f687b7162c6038177181a0a2c1e8814508de341c1338195080218dc06a82a70776300c08984e30c1e026c04681bb0c7617441ed801d0b5918ee1338177032a044c145858b18060f442718c0d180e051404d82a70776023400e87f517ee1fea305c01d0fea0cec29a446f8516099c0bb8c0d032a0f44089858b1806138c60381450136341c305811308020a2c68082cd08de107c241460f85160614166842f0c7516b601487f70f961fcc1108d788a6b00743ee43d184ce05dc0ca828b0b16341c20086370b5a14d423783d1013a120c20f860b8516099c1538b0502ee30342fcc3bb005116b633b804b0599169e03286b705991676026804f035d163e0ae8b3a8b17099c127c24f004e079a007c00f000e02122c4c2791a1d161616783368aeb05fc6b0456b8aba156408f453582ee14d22a4c177187214d60d78c1707a20652294c5c904de169228bc3b10b7e054c2e0450b8842143408f43cf879a06fc1e783c30865109e13885370b3e30b4243811e82a7109c616846f02a50bfe2a982fe8a13013416a43618056358c11d823918ba16f425c8406801b00341b044e3801a2662268c00d0d2913360068b0c8403003410044cb801a16b2246c00d1429120e006868e88f700343224471801a1bba233c00d0a511136006860e840b0034102412b801a04aa02ec00d00b9035600680d4817b003405e4443801a361a219c00d09c5102e0068466880f00345e543df801a12321ebc00d177d01d60068074849300346b641f9801a320a0f7c00d18f905960068c6482a700342d3411f801a0f7a00dc00d003502262f5803880e7093c2cc82490112054c50b858900e6120c0f7811f0866009c0b28407081501ce105807282a702244e98a17011207bc1278249041a284c4f980270866059408f857703f220742c78442811307bc219802702da31840a980890b3211320a9ca1703de30f421980270482165c1278c6102da0f5c203858f02a5101e01382410b2e093c238815383d2132a044ca1703de30f4219802704a60904124824f02a627ac630816d0906101c1eb84eb09e211c404481b503d202fc24a880508f60c64043448383de10cc013816d0905054e50b8153004e093c120858f03d207bc219859718c2132e24a881682a707bc219802702d9053e0a9814f1399054e013815902a6271a221c027049e09040f48495101d053e0ac814f13a907be5018a170b3a166c2cb8443095e07bc2c989eb086a009c4f989cb092a255c4ff8157099510d60068c8f0869132e40882ed05ce27dc64089fa8887009c120824f03d2163422144af8b1a32f224ac027092a27344e781d9132512564d081d703b6265a23dc027139625e40c38a0688e3166c2cb84030d7d02260138253048206542fc8088889b20b4157880a8887009c2cd82410b2e093c0f38cbc80c700340cd819700c6310221fc00d051e05dc0df8c0712ea036432a8bab003630fc24a43db851a33ea03ec00d00ee01f21e8c00d080203521dac00d00ba000a18ec8df1246228448c8675123d0c4e0068c6b0b590abe644869118cd07fe114822c828304e42c78c12801b0504157800d03fd0abe1cb83bb076907fe1ca83130ee900361cb83d107b60e142b2843f072a0034157831303fe1dac2a08bf1063a0cb45eb443f872e0e541898770876b0e1400683b1076910662f8813888270ec42dd41c184be07021dac5c10b760a442b5438b8bba04e2166c28b183d0ac61348d3e827f09ac62b408984a6104a00cc2e5059900565ab8b40801b04fc0068141068e0ac41c58788801b1df40a083b5027e005400680190b2e01ec6048089000510565c182d116e90e9e07f8ae282c32b0c20c8aca827f050420a8339027e0e9c6dc8ca302c10e9e1d38414887b02ec00143a781ce0e9c3bd443184f232a2216c42d08622f942ba8bb0886315cc2bc8bb4885b2ecc5f3857717c510661708ad4878f0a341e3441583fe0502209c027032d0f5e2058d9a878f09ac1e343c9842e096c28484e4876f0a4c1db43af843e08b215ec687094e0cd2159c62b09c90ab61388d5e82831e141c881410ebe0af43cc82ad0e7a089415942ad8f3e0ab43c241ad82e2026434041418f3e06b40a083ae835b06b4395871708260f6c1e483d107ae28fc35744138f3e35ec3bc41ad835a1e9c20981ad0f4e0a2c153823d01ca005400c86e5014200e41dbc4bd036906b614581ad054e09ac3cf41ad835a1cf41eb83d107920f6c20a86fb076e1e643cf82270bc2) (ReplayFast.packedGroup 6 0xc23f41e980060f3a0f2c003087d018e001806280fb000c03e419380060c4a006c0030019059600184cc829b000c100412b8006132a08fc00308cd044e001844c81f7000c09540f98006110a07bc003086503d6001840a8167000c203408580060f7a041c00307ad01d6001807480af000c124401f80061a5a00dc00302c9005e001811e8017006c001c54b07a203dc07d80f507aa000c0058239003e08a400b826f00ae08342c387a880af0f44005801f002e09bc001821d0ea5007e1bd83d0802f002c11c8003052a03dc1e880f507aa152c07d82290446064c059873e801703d407d81e700060f44005851706f5002e07a80f901ee0f441ea854b001613b40cb800307b20f4c1e583dd072e005c1118b3b01fe1af200bc00b0a961764159400b8a96000c07b83d101ea0f540a483d3079603ec231837b0b0e1634111821d03d2084439940038006039400b80f707a203d41ea854b0e6a002c2c683d101ee03d41bd826703ae044a00bc05704720904103801704de1d9200bc2390482081c07b83d101ea0f542a580fb0e6a020c005c3d10ec6089c1bd40038016005c001801f0db2159c042838f0dd1007e2a5800301ee0f4407a83d502920f4c1e5814d003e164c231414d83ca1d92041c587041a1602001c3d10016005c001870901061b64037814c8b0712cc0d6458183260dea2a5c54b07a3323c37b86fd03ca0f422b3c0f901ea332c001455184ba0a722a5c0f501ee1e4a2a4c2790539145e11182290e7d142e5f78d7d07011016171840485ef0bdc16b44ef8a9a071c10744e387ee0fd42d044c781ae01d432a403f807e2d020a1c28f02ee06bc09d859704e2131c03a80d70285131e1388597051e05dc32a8c530a910d861d985510b8a0a4c2df41058b8a04142928360893f096c24f42d185d60b4202fc5c700bd12ee07d850a809f0a4c027405384de014a117c3f7045d094e122825285ff173c17f44af89121802250c0271395062e130818a820f19cc0834433851e10ca24fc275181511c610f846484a7094c23844958766316c2ba856a8057171401544838b8e26da23fc5c90a2d11be138849d1ab50ea603f89fc813f027c6df42078752000a0f2c2070156165c24181e5075203aa0f2c0ab08fe0a8c0f2846e891b30b42d4858d0be1064e0c98735043a1cca241c00308ff30ec103c0e90a76081c05581e508fe1d8424183b9067e2bf2241c06f0e1204e43ac447f81d214ec10380ab03ca11fc3ac839707960f742488347064e312c2d0447f84de015a103c5df0bc6172429d820688eb097c3c7446f81f203d41358195000510ee3658da087b7087414d42b385661ce21e8c0e70da10ace1c68786851b0ebc159866a829f0ec46d7409f8cd618ac5f7809e82971dfc06f409f9a4e34546d040158cd632a2009c6c50381000e00980030472015a009c00305160a2414680130e861c743aa8731002a323c37f401581ee03d409280ff1671004e001828b0026005c072809f05120a3413983d307ba053c0a5856705460f6c1e8843b050a0054373443b837a18b431981d30d9a353c38c43d193be1b5a0a5c0e5029e000c1458013002e027c144800b01060f6c0a5870707a21b5a1edc00b002e020c38286d507a3023c4c1414b81ca06f40a5862d050a1ba43cd86de8297000c14482730296074c3cd870e829f000c145872f0e3e053c3cd8724829f0a241458721051a0f4c1ee8567002a1cb20a5c7530e362be43a040158a86086c5b740038296000c1208597054e053c00a8c2f0df9053e2cb83dd095e165c24a87408297000c120805781f603d40f3401581ee03d40a78a02800703e407d801504d6000a00ac01500ae323c07b80f502961e4c375414b991e002c00b86fd029605340728082829703dc07a81870295044e0898a96829b03dc07a8ae515060534571405781f203ec152800384ae039400140158002306400a805684cf2d245ad814d155102ce2c3820c80af099c02b80b301ea03dc07286d301fe052e54b8b3b0227054459c40b381ca1b5202bc0f701ea058c07286d0802b000460c83d907a60f2c00983d10942326c00a84ef062e0d0c62280f701ea059c1ea80570de1005600580170156020c07b80f5191e00545718ae515ce052c37e4015991e03dc07a8113002a02cc54f8a9702962a6a1e8c2a5172d000e0058013002e020c00143a981f203ec1348cc91946095a1c7c49d04e2332200fc269001603e407a8017003e33221bdc0f701ea131a182c2170459081e1038766859719b40e04207814e1d820f2c00b002e020c09c8c76832708641118744822b17c4616411380de1baa082c54f0a96101c6b1405f88fe017c2e0839f185a08f423a405f847230b202ec44d1649013e25e85c2808f0d541ab8305064900a607280470caa162c145897502ee099c1268bab040a0a9c0f581e7021234f402e859d01ea10fc2c08a11020a017c02785d70051013e0278821106e151442085dd1085017e1d183a906f5013e2c084a707460ea46d086cd06f618cc027880918861eb2027cc430f5d011e089828b04ce0a9c023804f03262712027c28b008e044c2c58c07180605dc5f6820703ca00c460980e5009d011e1e8828b0b16300c1338177054e017c5f68207022a011c2d385e701ca0352023c17700be2fb408a81130b160a2c4ba8031040a))))) (q (q (q (ReplayFast.packedGroup 6 0x8a440a429984520a621edc27707b510a621482d2828b19dc6748009028917ee58781f48763171c1d845f984c6199a284c08d181d10a62848429187a06ca208c439082116661e184b900b9138e5fc82fa8763017c25e83b10916138c27b41a9832e06a42d442498b320a4c4ba817704da0edc6a9809b049201d432184d0846b096c07f8611046a077212ac8e90a8222d208fc11f04aa0792231cc6908c617ca2d1cc5b0bfe06ca201c3ff0806168a2ebc45104a5071601381c48a67171c2b54501828602ec28041178a66045a24ac27f0929028614780a08a0309c4280402b8a9a00aa104c5c70411173e0bb823083d30a3c0f445a78156169a083c25d020d170e13c897a83cb09b40f245c184e2124c2d445bf84de020c2d245b384ee32a22d6c075181907160bb81c482b7056c5a6425785120f020e2c13b038a0ed412b454b827a152a018c17704d200c22d3c001008a11dc63641c5838e04f40e245138766144a2b1c19b09f205ec6cf454b8ac608421e7ccf702d50e861a98a88871f05ac2a5816283df05ac0b183fb19a900c66138031032d05561e7838f157205545af41c9809605aa0a2c17704d2359c6134011851609a433b83a100221b0c3558cb903dd00461458177028a19dc00881c8832b066c20081948b3f0f0424444ab88a612aa2b5c3b31b5115a6095824088c70ecc23141f9990a02040fc45678bb204e22a5c3fb08c100c60188c8a8937124c6b141f983f201e400540ad95f62b3c0568b188913126c244801683f307e4005438f8a960f3a0b0c38f02c1143e5688b1b015a2bf20fcc1f919690d761ae850e8aa304246da45018926305a1ecc581078e007a139c581003e11342f185cb0bc217741ec886900de24c4434801d114a1404499893704e6351c41a843901fe089c5b48b3b0c7e2b9a280c9331186086c2b488c314762dba1ecc581003e17742e585e305460f640bb8029114a24dc49982630a02230c3d08b5912310f6600f85810bc2172c2f1827308990ec6089812c857b107c0d942738aa224da00fc0eb072a007a050c12f1445007e075838d0b0209cc03d844d003e01a4470827907b202444c0885a803f160407582730ad60e5c2ef84910b4226dc137838d032201ec11c823b068e11341918327061e0c34659801f014234ec10788e1057a01bc0488ade857b02442b382bd162d09ce226853b04e50af64258217109d06b625381ac84e711344738273014e23b2139c8e70ad603ac2c0844d0762172409c885500de0cfc4f68091138209cc30d82bd0b8115ae2b588dc8b3b04ec60d454f81f635da29bc25d1809081e2e2859f040e14dc095854f1aed12662588c92890f126424380168b3723b447488b083931b0c0e4458d927624e4462458b826219022b3c56710d9160649a80e911d615ae29d844c801f003c64245258baa36a228bc5170a49159e4358543109d15464458a4b1261152e0ae8a9c8783166c629400380060f0229ac0030b65001600180048a4b000c3314517800617f2266c0030bf512d64bf8d26850f04bc4124285850e0a14047817117e214fc32341c581f20712100c27104010ebe33683ae88cf09ec1508da2889b1fcc1c687ea887f09e42a8433384d6178469f43318212363a154c01b0b4102f605e82108413154c60a839d0056325c25c84b50166181c00b402b838e1bb2001c33300561d7412f80030f4a08243cb87770f061e746c58beb0f210826199802b0eba000c3d282090df208a4154866b03810aa6199802b0eba000c3d2827b17de35a415442098666000c3d28209055e1ca2154c44d0f15082619982090e9a04bc199802b0eba000c3d2825f0636027c0df843e84130ccc015875d000611c43d2402b81ca0ccc37183330f3a000c3d28777050e0cc2001c3330f060ccc3ce82a90f2e000c3c8879b0eba00ac138871504721714292823b18ba311c39d820908ce1e2c1e4874d0aa6325c51f87290b2a04aa265cc1b098f0854221c1c702550db607f815e855716942d0823b092e1214089805d190e04aa154c3330f3a0aa43ae85cb055600e422142ab86661e746bd877685530ccc3ce84c708ce1e2c15584cb0c561a2c1b6853f18ce1ca415487910b8e04b2154c25f066636fc33886650551132e199879d098e132a154c2a907221db2265c66b0459131e1998225043e1cec029874c892b097c4be447f86ba1b02233c3330899017e25a805e88c71584027444d87061e0a0a9c5b502a5110e07286e286630ccc6bd83310f2110fe112873a86670ccc074838d0eb50f7e352846086670e54199853b07bd0aa615482ab086e0cec17943338666039c1c686e0886713ec28c80f4884f00cc6004333867a0cca203c5d305a63564203433384f20cca205c2c50586001c684433381220cca203c4b908250b6616282c3000e0b621efc0e70db50f7625685b0866335ac34482ab095a0cc2199c2ab066603821ecc5070c2d0f5e149823b047a08542da81b887a70434229816c87a3148400b43cf97622b540a88b60838b05dc11d81c5032e305c018800a87970a3c0978d22871f0e3c5e382e317a50e3e17782e917790dee1478dac862718a406d42b3862e31fa133c535113d04161498c1e8007000c08241438006050a124c003098d0906001849480bb000c02e420d800615aa0a9c00302a5081e00184268403) (q (ReplayFast.packedGroup 6 0x18ac5f5893709ca233c14781bf1a162814506813d0a4e3332067c02d000609e4067808d01f9033e12f8beb0a92036c1478279052a32a4338866f0c92180c4968d41107e088c1c985f1048e033a06dc937115a0f2446740cf928a20fc2bf80ff0a22057c2d2812319b500b60018a3f0a69000e016829501e603bc00180cb8196121424b8569041a147c23f40cb9a3216bc006852f09820902001c25f01e20d8413c8295134a0a5c335862b0706038414a89a5125209e414b866b0c5619b406f8095012e19c435688a3117e1e040de80db0196033c419843909b211e400140cf819e183a078c5130ac212fc26080f1037e020c006835d092e15a2078c279195219ac31580e104f231a42b08361011a0e0c6a080bd195219c435686490cda19644518833125203fc0468293087213640af8477024608541eb81bb03be16a2077c02d070617d206dc6590c42036c0ee81e1030e060c0c5405585560f5c0ea8d33183633ac095402d84f20a54079825f005a015407780f101fb141c07040f1988e023430580c9852609bc19780c919b903be13c85fd1951015614a80f300aa17fc0a689a480ab09e414a80f3052e19ac31582350a46053430580e1012e025402a8247072211a45b44055829a02ac0a48054819334cc2cb84bf0982054c095816500360d6464385b90b520d9c12680ee80ab09e458f8a9f01e203240658054805b0a54079825f005a28a4298826f19da03f40df8aff188e0a4413c8d1d02a61544089830d1ac205bc654866d0c9a0e6c0c480690d5101c6685852f06d900b614a80f300e20534016804301790406089837a80870c6c11d8042817b0a542434043825e36c40b5816307f60db2016c27904be0a5c4bb8279052a03cc038825f052e19ac31580e1011a19bc30186710d5a1994324866d0c42053402180bd047a08c401688a511521cdc40a80d1012a136421c84770afe14442d083d70246057c0808187000a036c31180cc805b023411e823104760a54079814d052206e40168925106a091c26c80ff02be11dc09185af07ae08542af82a8837308f4118823b029a0a4441d80ff1252091c0af812307ae08540dc82ab0abe12fc00d402d811a08ec14a80f3052200b421c80ff0afe057c288812307ae08542a885a0805b0344046823d0462010c0a680ab0dea025441982470afe14441c882ab08d2209c1eb833b059e1a8417982f5164200b402a40bd84f20a54079807104be0a5c335862b01c2023433786030ce21ab40a680bd0b5a09e412f82970cde180c33886ad0c920a540798071057202f40a68291107603fc4948d33048e057c09184cb06db054c2ba8112857302f40a6829103aa0ae421c80ff0afe057c28881230b52306c10a849708850ae641982470afe14441c885a9104e11dc24f4247872200ea0eac55f02a615442ba85a90a22006c2bf8439106502f609786a702a606ca038c071052202f426f822509c501c61488071017b154c12380bc80e3137c13c825f052e19ac31580df04f2097c14b866b0c56038413c825f052e01c42fa823b0ce2192458f80cb019202540ea829104160e4409182b90a9e00ec1b6407184f2097c14b866b0c56165427185f501c2037c02180d100e2032c0ea809507220ae4234803b16d10ae6021860e83ab28fc393407184f20a5c33686590c9a188405580db03aa01b403882b900aa2a322a7ca3f1019053614985c50c96153c0a6823b0c2204ac2ba80168c23171428c8c5c8a9f0f34260854e846b2d3c44a41d5846a07540f1460f8156052402a8a9e8c1724a445f828d124917fe51f86568bfb19ac291c62b0b2a139429145f5947e22222d6c8a9102a10e426c81d50afd165651f888a890f121c2fe88a8817b0a442e285530e0613bc64b80bd1859154624284970225152612e8beb115914d612e8beb1125148e51f887a89c728fc44744df947e21da24fc33b09bd122e386888a88cf0abc45641a98cb217d40b781a88863116c6de43dd8c56350a059c05f0b8e0aa400d848b0bfe02ca0a1c4e318cd03ce490802b91be2474015892304be119c4438c4f10ca050c45d841d12320f7410b821d114203cc417402b8056237c0948105040e22ec48f828d0aa104a6443812784be1522015c8df10ca09e448e84310cd619c4337862b0d5a180c291812901c2049c046802b123e35044178439045213642bf84770a221682094c52311be247443284310cd618ac09481278b2a22ea001c21f0ce21924336865904ba03fc0de815f093e0774093853500051656272855192320e0c48a41298b8a247c218866f0c0619c435686490cd618ac13c8287105e10e411480e1011a136423b81291142366468541298b8a247c11480ff02be048c1eb81290afd136621c8d65065a1362143c293050d148e46f8865087e221a266c8b3083a29f21d7c6030af9050e13d89951a5d03ce063814281e3097c07880f30f2a1d2c2fa83ae81bb2ffc06e402b8b8a00aa21ec12f16ba10f42e744878c6a089441d443d813a026c0e8800a835309c40d4414382ee050a02ac4cd00a90f061df863911c506561c18926828715442d6410582ee0a4c13881430176027421e8c17032a0f04243812b027a04121cec38310cd00ae60a8553192e0e7426084bf0056005c29185950b41181e43d828d111d1806438828d10a117fe0898cea8bfb) (ReplayFast.packedGroup 6 0x10c50f805f1019010e446827900fe097c43b82251b7e19ac337862b0c0603842bf808d086e010c44140158006127403f825f005a287c63380990e1a18c431582290ca619ac00a883880bf07fc1148410805b097c63380990e1a18c431582250ca619ac45380158962069a006c2950056248c059891480070034001802d002a124416d8866801b017c00a800304de00b413e851f0a5e12446c883491af601a447882af110203d42ba84f9001a10842128d0b03661424459406980d2017c0018015005a12446c882db013e24a423888be813f017c0018015005a124416d809f055e222204fc26f04fa147c297849101ea152c2ba800c80d3017c13d8003002a00b42488d9100d2189414f838080d3017c13d8003002a00b42488d9105b624a449285411ad2004c36782290c1220cc2d984091111017e00a826f000600b4241849105b624b2016c003002a00b42ec826f198d00b607288df123e017c45d821f08ca0054001802d0116245202fc1fd002900b62e38922802b000c00a802d00be362c433405f90ca00b600a8393002a245400180c9005a160c444402d8006005448a892d0bb212442d08519136e08e4325805f01f6263400b401581ca00b443280030692215c0348875073a0052034c0d110cd00b6072802d113622a400180cf11420d2406888ad00d2269458a4069800600b4067889b11420d24068846710ee22b4248826501de02f404f813b1ae2032a016c0e5019e01a401688b311e20efc31c4069805a26940678069119612541c1893280d3033c016800300d2269406d801301e30e0c31240db86920344467828d130d034624885c700be120c1548239097216f421084f480d322ec48f83bf048500b600180cf01660984068806911e2223c4a2891f09220d2407780bd013e04ec6b8802c80d30344067800300d2220406d8491069203bc07980f107d214f2079c5a109f614b428e80f481e3208c1a484911ae200b404e813b07aa139c0d940db91be01a603480d10006033c11280f1092203cc1a4822504c2070400985b10cd614fc253862b1ae2349c016808d000e04642ce80db101903ce001834909220704335850b1ae204d401640f18006033c0598383063901a60688003019e02cc13088f51126248c13c8225051e12441a480ef107e03fc14b866b0cda18ac32680e1011a35c4016813b018606bc03489f481df0d240978b5d1b7a058c0168453000e0482068c003019e02cc06885831289034600180cf0166160c47a82250285033e07288a311c603440678929125a17ec45f40d181a2033c494800301de14cc44440ef917e0efc49240d1819e238c4d28142819f228c0678003122a124406888e3125224b4112834904c2070444485b10cd6129c31583dd09f2349c6a2883301b70cb46ba40d187622222067c0cf055e24b2067c0030b8e017c48a83491afe06b452e805c819712441a4802c8193176424883490c9610cc2d040b38b8e017c2cc80b2805b01f40164015909a21c433a88688007000c00a80e511dd028621c8227019d01c625684b111250056001801501ca215a00ac0a10006005407280f301a2039400180c9104603cc478843900e223d40778477095a10ea038c071019622cc47282210a8a080c25488e2819303940798003019203460a688f514621332064c0e501e6000c47880c911ea17c40778409090a22cc2df854302662fc40b5808d05790326072826f0b2e0a4c471853103e20cbc064824b049a026c04e84d081430284072800319fd028600a80e50006226c47880a1078222ca050c0a10006208c44d863511e210e407f80ce814303cc00180a111ea0c6c125898b17ed0286097816302d60fec63580a1025616bc080401581ca0052067cb69012b351459d4043868a030a00ac003147e2202001c003002a23240218941083a24c404a821f00a90256001886f008600544648941083a24c412e8d170cd62fbc1c0854300ab0e2449e4015802a0a3c0018043128209ec437825d00aa06fc51889a7081224f4335829910710156001891d002a010c4a0886f114e01541118225107224f45c38dbd052a0c6c1e5823b09861214246405584ba015449e828f045a16c433584a7134e142c2ba84ef047604f400b8d33124d015633a80948087000c02188c900aa08b4335862b09ca02560ca89308087000c48e801504f2053449e886f04ba01c44538225052e19ac338862b0c9203840468927008620e415d824702be048c06d8095012f033c1558485092e1474095805c812b16e42db8c1a80ab085c10f88a7188e24f200ac00310de223413b801500061c4c44640038006015442880f110ca097c04a8875083a21a425685b1043e0e244384095829a18041ce886880ab000c12f805517d621d202ac00301e2219402a807110990156001886501e20534438825f04f2089414d88670cd618ac0708095012e023433786030ce219242e1871101560e740218869100e091c068857f0a220154091815f0206076c0028615062503c60018127108903be1378d910229037e19d858480e306fc506826f00e1036e14980db04760f5c10a8551019d036e1498d3306da131c62d40a1892e154408d80a102560dea067c5af05560aa429684c100b900b6193832305820c3c005400384be2fac01680031a0500b6016800304f2097c0678ca90cd6))) (q (ReplayFast.packedGroup 6 0x1ff423887cd0232004c03587b28027027c400809d0ffa11c43e6825f023208a400985b10a7e342c078406b881201aa04fc7ff0232027c29887ee813f1fd408c85290ffd027608c87f5194e1ffa035c2af0f7d01863ea80e90fe9017e0308516808f011c477893f0bba24f2023c04711ee176c47c40478bce178c4a4404580be037c476403590e6000c3db402991960864454400f81d2011c11f80e5001e094414582a71a2206c40258c22801f308c0238251047e0e8c145804b013a003c6c68d3f0a4a17a40d884e703de2c14022883f14c63542007c24d1b1202740258047075a094411f808d051601ac0078d51056200a460f80e90002129c23b8a63063e065c01a81ef0ba20e2448688cf12820374139406b813e0116022895501d201ac3d8409f84a208fc1458d3f02d606c42c981ee808f0eb406b80d9000211dc07280e901da002c025809f184e01144aa806b0f6232640b580470cfa1f9a04fc25101b2035c07280ed0016012c074800f1aa200a404f818f031a2d6441e418f81b2035c076800b00960c240b5409f800211dc128823f01ca036406b80ed001635440cb8029001e012c1d6831f006a32640b58d49013e1a120c6c619196e1da20c5c33f1239060e13489b48237060c08d80ea830703ac0018225045220f404d88aa82fb000c2f9417b87f20ffc27f417992860a34466417598ce22420b7c43f112104660b7889d04f2097c08c878f0f8d05be07488a68233039c45340bb817604646cb846a817704bc05d862702ea05bc11d8bac82eb02ec313817501ea071c18d4175891e12da05dc5cf001e02ec2e7416f82ee0d6c60b41658aba28720afc0e711e5056e1368c5f12e6274422581c301f1054e4a288cf043622b20a6c0e1028b000c47940e181ce000c495839301c2051208dc0031285038607080e7000624d2070c11b01ce000c4558153000624ac00188ab029a089413c8003030208b433589210c5603840468d41107a06342954153877e23320a6c2250006050c448411b823605160a081528237046c267814d0282039c2f986f2823705340a2814101ce24fc4398947044a096c13c822d0d2619ac448862b02ee046c1db415381ce250a0a6c14101ce22aa0a2c14101ce22ac4a1867512690506073800282770ecc149804f036205fc1064137863234b205ac857016a226a05ec0bd11e2226c11388228267236444f8225121104b61478d8914be092c0e38cbb0409016e313812f095603d2021c2dd00b500b601680428173096c2c440498962024c19f849909b6069460884dd02ea0cdc18a83e308fa012405c8cd0824335ec075411b811a17da08cc627025e064a08bca5f031e07e408ac17704d2309c32a859e822705dc0a24105884a0842021c043100504061aa835709120afa02ecda9073e04b42ad84bd0202021424084f7064a0fe402e41038476355a06fc10311f6151445b40dd81ba037a02fc5ab00bd040e1b4825482030f342cc401780f2005a07ecd7b0bc2100c16140fb8c5619ac18240f78472193a079c1ff105103c625984ad0f7d03be12e8298813706fc0978b5d1b121164005809b02fa08c2071c5571a1501de07a81bf03d203dc04282531a3d019e0be809b061e01dc03340db96ca2a8c0ae8b7c819f2f945e9836b166d032e5c8815b1555032659a836b179d02a60f5811707a1027e099844f02d5020e22d83cf09f901fe03f819880eb09bc4db40698a82151c44b403783da00dc1b2835e80bf09542cd40438a8a1f42016c5410a8e1f3a015c91b0a8a22f200bc179196900362a6851a8007000c138800d0b5600ac249801700fe304c1d48d5d0692305c122817b1a0a00b467e8a1f01060de422489590ac6129c2158c5101862c1404683871036038c41a402d8056000c00b8493069201fc1388d5d02f205bc60b8d7b0ace0034061808d015200b44d28bf311e2226c2fc88b2805b0914222401781ca00ac001801719fa245200bc017000600ac24d8914802f000c0158493001a005c28089a5008623c444d88b30a86098c14081bd005a0e02021c8bb1142003413d802b0006124c12d81bd03520b2a00bc8df002e02f43918886805b06a43634017802e003448a80f100bd005e0018017001a010c31986cd122a28d41088d710059017e00683810d9a18cc021cc67110d005e001802b092609c40cd800300560f4c0bd80170086245200bc017086a04da021c51d0b8100b609a80748057000c0158141005900ae072800d0b56000c20c802a801b0034001827100be010c2418d7b11e9010e02f800d0086000c138849d00fe305c09c85cb110223bc237816f1921017e006802d00be010e07288f4805b0394015400d800609c40068043052a000c01585d905590036006800304e201a403f849d182e00b42418945119e224c10f8722805b097c001827100fe127460b802d1196223c3868a47143e2122016c25f000609c403f849d182e00b443d8607043e122c1c18888805b097c001807f093a00b450f88490e1901a649182950056017e00180158b8e0ab2006c00d000609c400a8043893a04e463185c51259005614a802b0412248a006c00d04be000c4a2810504f20a74447400d84be000c138800d00fe127400a8483182e224c38682250452119c50f883e802b000c09c8571052a17c40828c130a22127403f8015111a) (q (ReplayFast.packedGroup 6 0x4ac244840107fa04040c5803e804f0a24089401784d2343467383f500c9003e00581490116003c0bb8017128e2d644914017801e05dc0728289002609a4531813d002e009c2d3825701f200c433b84a714d5009e09e8177051209a40c1811500f2071200bc0e5004e004a007c0e5002e003c04182af00b5005e0728013008e029c072800f80aa27a404588ad0016020c113801680170124005883f01160abc406817718f620f2005c0e50026020c007800b00a2009c02dc5e111210146157800a804f029c023400b92460394041800b00ae005e4a285dd128d002e007808301ca0a8c0528017125a35c4013800b021602040b94027826a06dc108820b02d60144013810d0a1a09342c3842109761594257847306ed003e04182a304d205dc046823116ba189c007825700b61aac6a38923013217ac6d88587030a0724031409982ee09a4118800f04ae04bc0e8862716ba165c09f8c13093a333c6138063025a0dfc0f7408d81060394009805700ce012c046838b0127029c4a2408d928e0394053801280cf247c2ee89208093012404185cb0ba2022c07288ab107a250c05d88cd077e09cc1c1892a8093020c2e5889118ce020c2e585d5008e03940098891050617444a1806703e618c432986050d5a0122033c0830b96174404580e5119a22ac4a180130436019a045c0e5010b0074009408380fa00e4267826919e2012a03ec0e50025015e0098057119e029c025405780ae004c607801d115a24b41df89370ae2054c1bf890d00960d04267835716cd015e048801380fa004c02b87c50fda022c3fc4057889a1fe402b87f7077e1f2c075801300a709ac678401381d6015c04287cb00a61ef400987c501061fdc0498047011a1fec6a38d130a821ec4364822708720eba029c08d055e1fea009c0530026024e2f087f880a7014c046c5cb0ff1014e04287cb099e015c2f580530fd902163fc85cb0ff61074041c44d00fb0e0c3f6406d9876219400e8aed0156021c2f0826b131220bc1d388a08097012c055804700da0484025804700da007405580eb0bc209ac1998d5f015602940438aed00fa0e641d0407d8156029456d8ae7012621ec447821b10ed01b602589f91286233405580d511560efc49583831269019e448808f13d1013e06989348097011c03688cd0ff20464479804b0106250c2f6821f00ce20f403e8085009e21ca042c25f04ea09243498890809f23cc4668943009e05e449a404f91e609d4077866f0c06087c1d9818f1122248402784bd02ca0d2429f85590afa0214612407d80da046446680831286012c2f6807d0ff1019e0368119119a020c4a1804b0bda1fe4023806700fb22ac0de88f3043e09d402380e1076603ec448822d097a19ac315865b046e168a033c8f3119a250c10f806702c605b42768179126a031c03e857b10e501f6479822d0cd618ac67c892100fa04c42fb80991121019e2f6811100ce32640f788f3119a250c10f8179045a24d4335813b0c5605d2033c94311e60424439825d021e233410f8c290cd6125431589351242031c033813102e9019e005806702dd020e025806d023223cc3fc88cd008e17344a3808d1b1e028c0878083083a162c49a80c70016019c49040a380da1fe408c88f307120382046c06d023223cc466883d043a041a025c06d02321fe446680470286012c046883d13f2028a083c4950301028e4a188f3043a063424a8934811b012c47988cd13f2250c10f818d126a151406984e50c5e197434680a306de048c64c890a8097012c4794083919a11c44a188910662160c439404b9122233413a818f107a041c046804b10e6068433582fb1242087c4a183490105012e6c284c50096051a083c8cd1122063c41e8c67013218cc08388731b0a0cc40ad855502120f4c619894312160ea410f82c716262a2c1718b10831f097c4ec83da828701b408c88f3119a011c4558143126a06044a1818d112203ee47980fb18cd06362b58471128d06061c48934828701b408c88f30ff20da4070411980da03943fc406d808e01840018d7b0fcd018600180ea80af0e4c3f640558ff6023c449400580da0012023c057008e0f1c49f40479282011c4988061083a2322023c941008e23bc03088c908e20152023c0e500c223244a080130072050c08c8bf10a86011a08cc061119200742fb80fb0231050e048801280c3018402bc05701d50186072801300c2050c15789408287004c0a1803880c300e403089410287172c49f4061911a063449e8143023216ac6a38089107209ac1138061030221bc0bb8b588303060407f8d951675063601c82950ae2011a0a1c01d00ae004a032c065059903c64a5893911a103b65c684d3171d028607f80a081bf2dac5a28159171903760df828f049e33b40f58aff10b20ed4290847a81b32e745d182e31561027e26785ef0d662e6200cc09f082a0b4400c40d786ea0be4431409f882a027c17682df158d027e55e82e7176d027620b8cd90825025e35984c917c101ae093889080c324741c6891680af000c49f40138fea03a400987f50faa015c40080610ffa19d4226837d0fdd01861cb87f480af015c22683850fe9015e3fa87d5002601843fe8225077e1ffc3e687ef0b92015c03580970fd101ae3dc87d502861efa030c7f500260bfc1e487cc8027018404f8801013a) (ReplayFast.packedGroup 6 0x842010c0051686005454b4007952e2c8c0028b4301a6005405a803d167e2cf45a08373163a2d2401080c507ca016416c813705660b14161838507120dd45718b45000e0f0c5a58cd705ee103c2b98503168e2c043ca846d00bd01660028b43071a0e4c1c183ed07aa059c41d8573021900160028a96808701cc2c0400580862d040848b3f0612031c59e8d29017a0c5c0cc8b1d1646031402c802115c6010400280cd0b2203f403c808518620d2469240fd8b22064429c8d25000603f407540cd96762c745a481ed03b221340378013000622aa002cb3b06ca2d240f681d90e6e033442680050c4502f60848b3f00862d0418480c7167a2c7459d805918b20dcc1b18cb11692076445040598216010e5a683bb0086011c19f804302122cfc06880bd08be115c0a48307167a009402080590652004c3068b470006041c33d80ef07d62d140008c20817b327c0218109167e03445a6859302122cfc1c3839116462cec08880bd01ca0a94139836b169610846718ce50b5224aa088c079010a03942f9404382122cfc0218329168d010e0848b3f01a211741838b3d06562c04012804117d2138459c8b4507d603bc33f86130086054459d410f800e0b22086c4171695042e1dc8b408213043c580810b168204241808a9701b22cf4660810d065a2d1a087c42306020b5a086c4e71699042e084810b09e62d32085c30108d230f40b141098b262d32083c0030be62d32080c9210282313207dc54501e103e65428159150d03d6114894280b30b7402c40f385ba1102077c2dd18e10056177801481db0cf400a40e18676005206ec34100290366176801481ab0bac00a40d385d20052068c2e70029032e1728014818f0b8c00a40bb85c2005205cc2df002902d61788014816310dc00a405d8baa0172057c38908c50236183808c81530a5407040a382be1f5a028c05100f1026601c8012812b133c025408d871a3162045c2250f81020635c808101d9020e00080ea81031ae426a84d71725016e328805b130a2b7202ac055002901e6001808480eb0abc43a4073859e0052033ca3f1121019664488ac805b00b422640638a8a150446a405b816202bc542405581b22abc55682e71735014613780498bbe26da01fc01502c23124065402982f60b2200cc30b0032005200dc8ab01fe20f200ac029003600541c688d88053006c00a88d6803703a407280850002006c3ee8267005200e4023890b0bba172c024890d00ae292c4418d470142209a014c02901d217844854029899e03a448580530095006e000885c802b00540738127003614ec3dd401b80360054014838d0fb500a60148447007d00a600a8029029e0e344814029807e00a400d85370fc900fe29d8029002a00fc07387e4807f0a4c00a803f0402039c3da403f80361f8a014c02904f611d2014c01b0fc6097c014801b0fb209ec3c74029802a00fc024802900f6177c03a838500360a5400f80510cea14dc3e140298946006c3ef84710b1200a4442801b09461f7c29b89ab10be18ac3d0866b01e500fe1cb80148037039c00ac0550fba14dc02a87dd04ce21744858015121a09ec00d803f0092258c0fa401b80aa1f7414a83ef11fa31e4480401590ba242c13c8015110601543ee80b904cd005602a826704b61f7400e8295040e01240998015052e19bc47e8603093a304c2d785111202006c1d2803b0afd0156001890a80a3214c423867510b5012602880490fc1014602a891300a2236c12f805b17d6243a02dc90900b6218403d891080b7014429b88da80ab23fc02487e100a2236c4d586310c3e09e404889091222172409c886100de27b405b8905121e0ce4068405181d22422024c0e7121100fe26783970006012c3d18c3b002500c61bc81e6805300a401888af01d222e2018c53b0f9100a607388b8802f13e4023401181ca05341478029002e0044097813d037e02fc275834d036a08f40bf811d01520e6a014c0e5000623cc013c11b16e1005e001834d01ca01cc0f2802680230d340728073051e004460f843d03ca13ac27480e102aa208a008c029002e0042014c0e501360532008c28f000600440d884e902aa20f2008c3490021009e07088f280230394001819d002202f441e80e1160a02d404a4011849636240bf823d051e07ac57f80dd10b2148407a8010802f13ac1904011885e108460f84a509ed003e2b68a2c801726cc41e400181ca00040078057001605240458083002e05dc0338b59128e020c000800f002e0394045828b00ae019c0bb800b02922d64466804b099e22ac531821913e2004467b8112802f0394000800f00ae002c04580130106005c2f28047004e233c525887a804f002c07280130106022c000800f00ae005c2f2804718e6002c07280130106022c000800f00ae005c2f28047024a05240478a4b12e208644564017829200a4465888f011e04944b8400f8002002c04580830ba217542e58027002e22444a1800f008e052421c8b691a9a2fec46640178ba2009c00785d5008e172c0a4801716d210e44a140278b9622aa007c22700510006005808b01ca020c00785d10b96000400988ab1122250c047822713d1000600580e50026020c00785d50b9617441448149011609a40bb8017004e13042da8001022e32741aa818b1712250a000c4c102ee09a423b800104ae)))) (q (q (ReplayFast.packedGroup 6 0x40e58047067e029c048887500de02dc4f6861b0c3a08cc343864d066a062425383cb010100ce0198c3b0072014c2e58c73008d00ce61d803900a6172c02380ab033e023c052803280a700fc61d800100a6022400681cb0072011c439894300ce0a1c050883c80a730ec01c85d1198900fe01f8c3b0072172c2ee80470156015c049403f987600e466285d1008e233413f851500a500ce2648071161100365288039008e007444d88ab0b960ada003c38700070034001800707120e0c01980e5006600fc1ab400d80060ef4003400380be039c1c4800700be0034001803b88d2008c0414003800e017c006804700060e2401d80b1128500ee003805f001a0e2463480971b7a00ea02fc383000e0e141ab805f01d5001e1c28383000e041c0754007800e03a41c180e50132017e01e892a800f0e141c18389000e00ce075800302fa03842f6400780be0e141c1806100fe01b461e8019059200cc003407f870a000402f838300fd01861c2800100be0e0c030807f80fe0eac0b4821107d20dd400c407f987a00641bc816c80c30e1402f838300da30f400c83ff00fe01842e5892a80c30184355406d870a0e0c108837500320de41ea883280bf0e0c1c28389018e144c036805f08d101b61c480c70a260e0c1c280230106017e036805e810701740828460800f0394004800680db03a4030c5e11255017e03085ec80bb11a40118c1c805f03c4017405980b211a40118293183a03042dd405987be008c234403f81d20046008800d0672004c0368d7b0002251c439809100de12d2008c011029e133c025800d0022053c03684bd015e1754678823d01ee0172008c3b9001a020c00680130122038419c84cf009602cc439889105060212006c00d01ca0d3c001805f10e605bc479400d869e133c025834f00060044218883d069e01641a4805f001a00441c4842910ca02ec06180bf007e13c40668b7702ba02f2066cc491a5a037c0028157030e03e205fc05909e602fa061c05900220e2421482b5019a13cc06140cd80b200441c48429069e0d2448c807301b502ee1a780590692017c0068011071210a443280cd16c62dc45b284f301762da2066c2b3189234b467c4011801a0394066834f00060d242f6801109d20f2c41788e3137a24a205fcc5916f100461a78003002236f441e401181ca0d3c00180cd06920164008400d801a36f407280cd069e000c1a48059107a0e4c008c5ed007d003605f828f069e13a40d981b5027a00341c18010801b00342eb40cd869e0332080c06b0095017e1a783490202017a01fc03f187a0552083c003125504061a7800081ff09ec1508d7281c3133c025892b007a01aa066c0cd0006039447940cd899e012c14a806a818f03340118cd48183107c3858460817b2a8455180bb154d020643a883f01fe22b203fc4f90102011a011c0e107f2115c0118109187a01060808b74805f02f45e14023820e0fec1fc83f508ae0f840a48109187a01fc0858023156a2e940638ba080470104017802280832d4c54c80c716a1008e5dc8abf0082008a03fc1070772004c1fa83fb08ae114c1a8807f021a000c1fd83f910e600140c380c115d1043608383b900260fec22b8003021230f41fb810d03da22aa086c005021a075c54f80c716c904365bf80c71551042e1fa83f717aa106c0638ad68047008c69083f08213114c1e1845508ae0e3a083c45308ae346a080caa5018e2dea070c45301c20f0c08383f908a6038402384570201041e4f2804682030eec07840e188ae038207ecbc315a200545ee40fb81fa03ec06c80d5156503f65ce8ab1002a2ea207dcaad016a2e7a07acb3301b22cba079c0c7166103c607880b901a22b0a078cacb01b22ef200bc0170b1903be5d78ab701a22e9a066c4e708d100ee234803b172101ae077806b025202be06680ef023603cc06680ef1876004c00180af0152026c07884bd04be2db41968bfc81e730ec0098003015e033407780a9013603c4008811b16cd01ae07580ef019a000c03580af0152026c07884bd0692046c1168b6716da19ac315832d0bed03c62f9883d01ea2dc2035c00300d603be0a280ea819b033467f40d784f2097c0a540cd871203ac1f980a8818b000c009400f823e079408d800e81872de45c080c7155502f656880c7179d021603781aa80db01641a9400b801603aa02fc10111bd002e267804b0026000400e808715da2b9c01e83990015016602c834b00020d3402f8013068601b41a58079872224aa02fc05f08ba05241a6834b00260d0c267808715da2bbc03c84eb09e22bcc578840d07c603cc34f830305fa084c5418ae915d61014570407980be0d341a180870696004c5768af680bf0d2c0008059869a0d2c0754053800202ac4388057078e21ca01ec5e100a5009656080b9159100865e08bcd018e2b3a00bc0f101f6150446940079512030c0094005800a2d0c003801705fa0c0c54b8b3f167a01041f38025004215bc306867b01dd005e64f801680432a5c002858f1685005e0038005070e0e641c88a9716822d0c59d816d02ba20ec2bb8579169a2d2c5a48ce10cd233bc00b4007800a2d0c0038b41016a2a5a003c3b9000a2d0c0038b3f01a62a5a003c9c900422cf4003831109420dc41f6800502ce0f5459c8b43163a2c8c59d822b03ee2d2440d8cb301ae) (q (ReplayFast.packedGroup 5 0x109c60080370062040c031804597b22f7c0688ad8803b008c01c8035003600442b88d7b0092014400e823b047209640c882d3199a0504107802f0ae2064466682d3084e3004004804501de016c016404598020024213801f0ae20644666804b00d2011407680ac80d315c410f8225113201a407f404b8fa6087c045401b804e008c00d803500960f64033c0731701019606c80d515a900ce0198b2d01e62a4a019c03301a203645954007800e2f6c56980d117a1013e0028056802b013c07a8015016a2cb202fcd6f005d00ce0198a8e80af019402b805f01a22b52032cbdd179e034c5684061819e001c064805f8196015a020c04100be02e406c8aa280bf2a840688b7280b300d401c803f807e0b541e1810e804b00e42054007800e2b2405a8bcc8043008401280d901a22eea02bcbd3016a2b2a029c41f001d013e5498a8f01aa2a52000c08d00010126024800080970274000404788260002021c407000100fe4f28000807b01ec0004039871a000201ac3850001009e073800080470e54000401d8bbe000200dc5d30001004e074800080230d1c000400d872e0002005c00b001a2b3c06a8ad2801b005406c8bda80172f1456080b51781001e06580d3159d00161dd800080070ee4000c001002603940038001018a250c0028001002605f40018047018a2e4403c80b0800f000c0028047000203140068007001601ac0088dbd013d00460018001018a20f45b88b9102ba2aaa007c46900461182005c0050002031403585ee8007002c003806b0005002e00280070002004c006817d0006002c1d9805906fe0004062892a8017001c005400d800e0e24005c00b0002031402788cc80170004062801301ae057a003c00100f9001600280010026031407280a2800b001414a8001099e03140808946800b0a542d5800380020314009815f128e000c00280070151001600080c50026057c4a38003000a00d42c18c4f1122011c00585ed004d002e00080c50026026c41e81bf1b120a3c0f480e3186e0e6449a80731242036c277845100ed001600080c50026057c4a38003001e0abc448400384be2fac0254001801a30ec008803f007a003400187ab0156000c01f803900020074006800b164e001400d8872800700fc01c803d015603b4001842900862dea01fc095001900f600684cf009602ac0528091003a003461d8289007218f42f285d511220a0c4b7862d0c6218cc32c86530d9a019401e817103a6098458181a30c8e073c0e682851616251409181e3107e08bc0b5403d800201d201cc00d007a30ea000c001187500ce05c8a90801b00cc61d803900a6172c01f800d04c6) (ReplayFast.packedGroup 3 0x401c8011015600145448041001200a2000c0010072004400c804d004e2a2400687f0803300d416a4011806a00e40008027000a0044006892e8023003401e80871aa22bd40248051084e0f140c882d5003200cc6528055086a1414010810303f62302000c0350072008c0138003002600140088001003a35640218024803b007400c40018002017a012c023004a00d41f6801f0422002c2a0802a803b316402b4011800a009c0118035002200746b78d59085900760118005006a004c033801e8037008c01a80591ade35640054011803600740088571006a00e46188ccd00460b4c29c80270026001400f802f06f2))) (q (ReplayFast.packedGroup 2 0xfc00a80fb002e004c2bb8065178d005e0fd803f01f5004e3e780dd11a100460048013006a009c00f8003000a008c03040098006009c00280230002003401c80350076003c008802d002e03740178cc319e60024287401180ba014c023400f8846003a000c0230006009c0088005006a113400080668023) (q (ReplayFast.packedGroup 1 0x40068039006a0024003800f0089001e001800b007e001a004c035004600e4008803f000200d401c8023000a009c0018009002203f41f68211001a) (ReplayFast.packedGroup 0 0x180050a7e006c011800300020034002805d009d001600180050046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21653 : (runProg 6 (evenMask 217) (s21653,get4 s21653 0) p21653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h46 h64 h76 h79 h80 h88 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u46 (R u45 (R u14 Z2333 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2336 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2338 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2339 14) 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21653 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4900,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1382,(R (R Z6470 u24 24) u88 88),Z1382,Z1382⟩,(R u113 Z2555 113),Z3328⟩,⟨⟨Z292,(R Z5537 u48 48),Z292,Z292⟩,⟨(R u29 Z1566 29),(R Z6712 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2763,Z3642⟩,⟨⟨Z895,(R (R Z5769 u42 42) u48 48),Z895,Z895⟩,⟨(R u108 Z1852 108),(R (R Z7083 u24 24) u88 88),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2893,Z4314⟩,⟨⟨Z1095,Z6070,Z1095,Z1095⟩,⟨(R u108 Z2271 108),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3079,(R (R Z4653 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5362,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1422,(R Z6512 u92 92),Z1422,Z1422⟩,(R u113 Z2603 113),Z3397⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z5620 u38 38) u48 48),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z6819 u24 24) u68 68) u88 88),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2782,Z3800⟩,⟨⟨Z934,(R (R (R Z5809 u38 38) u48 48) u62 62),Z934,Z934⟩,⟨(R Z1972 u110 110),(R Z7259 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2982,Z4374⟩,⟨⟨Z1167,(R Z6224 u74 74),Z1167,Z1167⟩,⟨(R u109 Z2320 109),(R Z7692 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3205 u110 110),(R Z4705 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5416,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1488 93),Z6564,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2651,Z3500⟩,⟨⟨(R u80 Z394 80),(R Z5690 u42 42),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1756,(R Z6846 u68 68),Z1756,Z1756⟩,Z2831,Z3875⟩,⟨⟨Z984,(R Z5865 u48 48),Z984,Z984⟩,⟨Z2049,(R (R Z7504 u24 24) u88 88),Z2049,Z2049⟩,Z3005,(R Z4462 u62 62)⟩,⟨⟨(R u93 Z1286 93),(R Z6286 u75 75),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u49 Z2505 49),Z7746,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3261,Z4826⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5470,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1505 29),Z6620,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2675,Z3589⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R Z5732 u42 42),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1821,(R (R (R Z6905 u24 24) u74 74) u88 88),Z1821,Z1821⟩,Z2867,(R Z4023 u42 42)⟩,⟨⟨Z1019,(R Z6000 u68 68),Z1019,Z1019⟩,⟨Z2133,(R Z7622 u64 64),Z2133,Z2133⟩,Z3044,Z4538⟩,⟨⟨Z1330,Z6428,Z1330,Z1330⟩,⟨Z2522,(R Z7839 u64 64),Z2522,Z2522⟩,Z3305,Z4865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5326,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1386,(R (R Z6478 u24 24) u88 88),Z1386,Z1386⟩,Z2574,Z3339⟩,⟨⟨(R Z298 u78 78),(R (R Z5567 u42 42) u48 48),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1580 93),(R (R (R Z6736 u24 24) u68 68) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2770,Z3684⟩,⟨⟨Z920,(R Z5780 u48 48),Z920,Z920⟩,⟨(R u108 Z1861 108),(R (R Z7114 u24 24) u88 88),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u113 Z2928 113),Z4326⟩,⟨⟨(R Z1116 u24 24),Z6114,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z7664 u24 24) u88 88),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,(R u108 Z3084 108),(R (R Z4668 u42 42) u62 62)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5378,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1431,(R Z6526 u92 92),Z1431,Z1431⟩,(R u113 Z2613 113),Z3452⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z5644 u48 48),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6826 u24 24) u68 68) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2791,Z3823⟩,⟨⟨Z957,(R (R Z5844 u42 42) u48 48),Z957,Z957⟩,⟨(R u39 Z1983 39),(R (R (R Z7334 u24 24) u75 75) u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2987,(R Z4403 u48 48)⟩,⟨⟨(R Z1173 u24 24),(R Z6244 u75 75),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2324 109),(R Z7706 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3209 u110 110),(R Z4722 u62 62)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5434 u38 38),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1492 93),Z6572,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2660,Z3512⟩,⟨⟨(R u14 Z465 14),(R Z5698 u48 48),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1762,(R Z6854 u68 68),Z1762,Z1762⟩,(R Z2837 u103 103),Z3883⟩,⟨⟨Z989,(R Z5869 u62 62),Z989,Z989⟩,⟨Z2072,(R (R Z7509 u24 24) u88 88),Z2072,Z2072⟩,Z3023,Z4492⟩,⟨⟨Z1304,(R (R Z6354 u24 24) u88 88),Z1304,Z1304⟩,⟨(R u113 Z2509 113),Z7760,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3293,Z4839⟩⟩,⟨⟨⟨Z247,(R Z5494 u48 48),Z247,Z247⟩,⟨(R u93 Z1528 93),Z6660,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2679,Z3613⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5740,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1828,(R (R Z6972 u24 24) u88 88),Z1828,Z1828⟩,Z2872,(R Z4042 u62 62)⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z6020 u68 68),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2189,(R (R (R Z7637 u24 24) u88 88) u92 92),Z2189,Z2189⟩,Z3048,(R Z4556 u38 38)⟩,⟨⟨(R Z1355 u92 92),Z6442,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u49 Z2526 49),Z3310,(R Z4872 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5342,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1410 u75 75) u92 92),(R (R Z6486 u24 24) u88 88),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,(R u49 Z2578 49),Z3357⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z5579 u48 48) u62 62),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u93 Z1592 93),(R (R Z6770 u68 68) u75 75),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2774,Z3763⟩,⟨⟨Z924,(R Z5786 u62 62),Z924,Z924⟩,⟨Z1951,(R Z7118 u92 92),Z1951,Z1951⟩,Z2946,(R Z4349 u48 48)⟩,⟨⟨(R Z1121 u24 24),Z6148,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,(R u108 Z3092 108),(R Z4695 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5388 u38 38) u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1473 29),Z6538,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2617 113),Z3464⟩,⟨⟨Z360,Z5657,Z360,Z360⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6831 u68 68) u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u39 Z2797 39),Z3842⟩,⟨⟨Z968,(R Z5853 u48 48),Z968,Z968⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u47 47),(R Z7362 u75 75),(R (R u39 (R Z1998 u37 37) 39) u47 47),(R (R u39 (R Z1998 u37 37) 39) u47 47)⟩,Z2991,Z4418⟩,⟨⟨(R Z1196 u88 88),(R Z6256 u75 75),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2411 109),(R (R Z7722 u64 64) u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z4794 u48 48)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z5449 u48 48),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1496 93),Z6594,(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2665,Z3538⟩,⟨⟨(R u15 Z525 15),Z5702,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1789,(R (R Z6862 u64 64) u68 68),Z1789,Z1789⟩,Z2841,Z3986⟩,⟨⟨Z997,(R Z5978 u68 68),Z997,Z997⟩,⟨(R Z2077 u103 103),Z7526,(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z3031,Z4504⟩,⟨⟨Z1315,(R (R Z6402 u24 24) u88 88),Z1315,Z1315⟩,⟨(R u113 Z2513 113),Z7785,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3297,Z4848⟩⟩,⟨⟨⟨(R u14 Z264 14),(R Z5500 u48 48),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1535 93),Z6680,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2714 113),Z3617⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5744 u48 48),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,(R (R Z6977 u24 24) u88 88),Z1837,Z1837⟩,Z2880,Z4274⟩,⟨⟨(R u29 Z1044 29),(R Z6038 u75 75),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z2217 108),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3052,Z4580⟩,⟨⟨(R (R Z1359 u74 74) u92 92),(R (R (R Z6450 u24 24) u88 88) u92 92),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,(R u49 Z2531 49),Z3315,(R Z4886 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5353,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1415,(R Z6496 u92 92),Z1415,Z1415⟩,(R u49 Z2589 49),Z3375⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z5597,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6801 u68 68),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2778,Z3793⟩,⟨⟨Z930,(R (R Z5802 u38 38) u48 48),Z930,Z930⟩,⟨Z1963,Z7150,Z1963,Z1963⟩,Z2973,Z4358⟩,⟨⟨(R Z1144 u88 88),(R Z6194 u74 74),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4700 u48 48)⟩⟩,⟨⟨⟨Z88,(R Z5408 u48 48),Z88,Z88⟩,⟨(R u93 Z1484 93),Z6552,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2646,Z3491⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z5667 u48 48),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1735 u38 38),(R (R (R Z6838 u64 64) u68 68) u92 92),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2818,Z3861⟩,⟨⟨Z972,Z5857,Z972,Z972⟩,⟨Z2030,(R (R Z7489 u24 24) u88 88),Z2030,Z2030⟩,Z2995,(R Z4450 u48 48)⟩,⟨⟨Z1200,(R Z6272 u75 75),Z1200,Z1200⟩,⟨(R u108 (R u80 Z2479 80) 108),Z7736,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3245,Z4809⟩⟩,⟨⟨⟨Z164,(R Z5464 u38 38),Z164,Z164⟩,⟨Z1500,Z6606,Z1500,Z1500⟩,Z2671,Z3564⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5712 u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1815,(R (R Z6883 u64 64) u68 68),Z1815,Z1815⟩,(R (R Z2862 u24 24) u64 64),Z4006⟩,⟨⟨Z1004,(R (R Z5986 u68 68) u92 92),Z1004,Z1004⟩,⟨(R u109 Z2115 109),(R (R Z7572 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3037,(R Z4518 u38 38)⟩,⟨⟨Z1323,Z6414,Z1323,Z1323⟩,⟨(R u113 Z2517 113),(R Z7796 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3301,(R Z4859 u38 38)⟩⟩,⟨⟨⟨Z283,Z5526,Z283,Z283⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6696,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,Z2738,Z3632⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5748 u62 62),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u108 Z1846 108),(R Z6984 u92 92),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R Z2889 u88 88),(R Z4295 u48 48)⟩,⟨⟨(R u93 Z1076 93),(R (R Z6056 u24 24) u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2232,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2232,Z2232⟩,Z3067,(R (R Z4604 u38 38) u48 48)⟩,⟨⟨Z1369,(R (R Z6458 u24 24) u88 88),Z1369,Z1369⟩,(R u113 Z2551 113),Z3319,(R (R Z4896 u48 48) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4902,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1383,(R (R Z6472 u24 24) u88 88),Z1383,Z1383⟩,(R u113 Z2556 113),Z3333⟩,⟨⟨(R Z294 u78 78),(R Z5546 u48 48),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R (R Z6719 u24 24) u68 68) u88 88),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,Z2764,Z3649⟩,⟨⟨Z897,(R Z5770 u42 42),Z897,Z897⟩,⟨(R u108 Z1855 108),(R (R (R Z7107 u24 24) u88 88) u92 92),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u49 Z2895 49),Z4316⟩,⟨⟨Z1101,Z6078,Z1101,Z1101⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z7661 u24 24) u88 88),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3080,(R (R Z4655 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5368 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1424,(R Z6518 u92 92),Z1424,Z1424⟩,(R u113 Z2604 113),Z3412⟩,⟨⟨(R Z349 u103 103),(R (R Z5633 u42 42) u48 48),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u80 Z1642 80),(R (R (R Z6820 u24 24) u68 68) u88 88),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2783,Z3811⟩,⟨⟨Z936,(R (R Z5810 u38 38) u48 48),Z936,Z936⟩,⟨(R Z1974 u110 110),(R (R (R Z7308 u24 24) u75 75) u88 88),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2983,(R Z4386 u38 38)⟩,⟨⟨(R Z1169 u24 24),(R (R Z6232 u64 64) u74 74),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2321 109),(R Z7697 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3206,(R Z4706 u48 48)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5417 u62 62),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1489 93),(R Z6566 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2652,Z3503⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z5693 u48 48),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1759,(R (R Z6847 u64 64) u68 68),Z1759,Z1759⟩,(R Z2834 u103 103),Z3880⟩,⟨⟨Z985,(R (R Z5866 u48 48) u62 62),Z985,Z985⟩,⟨Z2068,(R (R Z7506 u24 24) u88 88),Z2068,Z2068⟩,Z3006,Z4466⟩,⟨⟨(R u93 Z1287 93),(R Z6288 u75 75),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2506 113),(R Z7747 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3263,Z4828⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5474 u38 38) u42 42),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6622,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,Z2676,Z3591⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R Z5733 u42 42) u48 48),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1822,(R (R Z6947 u24 24) u88 88),Z1822,Z1822⟩,Z2868,(R Z4031 u48 48)⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z6006 u68 68),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R u108 Z2164 108),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3045,Z4542⟩,⟨⟨Z1333,Z6432,Z1333,Z1333⟩,⟨(R u49 Z2523 49),(R Z7841 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3306,(R Z4866 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5330,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z6480 u24 24) u88 88),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,Z2575,Z3351⟩,⟨⟨(R Z299 u78 78),(R Z5572 u48 48),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1581 93),(R (R Z6737 u68 68) u92 92),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2771,Z3716⟩,⟨⟨Z921,(R (R Z5781 u48 48) u62 62),Z921,Z921⟩,⟨(R Z1867 u68 68),(R (R Z7115 u24 24) u88 88),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u113 Z2933 113),(R Z4334 u38 38)⟩,⟨⟨(R Z1117 u24 24),Z6118,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z2279 108),(R (R Z7665 u24 24) u88 88),(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R u108 Z3086 108),(R Z4675 u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5380 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1437 u12 12),(R Z6528 u92 92),(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R u113 Z2614 113),Z3460⟩,⟨⟨Z353,(R (R Z5645 u48 48) u62 62),Z353,Z353⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2794,Z3826⟩,⟨⟨Z959,(R (R (R Z5845 u42 42) u48 48) u62 62),Z959,Z959⟩,⟨(R u39 Z1984 39),(R Z7353 u75 75),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2988,(R Z4404 u48 48)⟩,⟨⟨Z1186,(R (R (R Z6246 u24 24) u75 75) u88 88),Z1186,Z1186⟩,⟨(R u109 Z2325 109),(R Z7707 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3211,Z4785⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5437,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1493 93),Z6578,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2661,Z3527⟩,⟨⟨(R u14 Z476 14),(R Z5699 u48 48),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1763,(R (R Z6855 u64 64) u68 68),Z1763,Z1763⟩,(R Z2838 u103 103),Z3884⟩,⟨⟨Z991,Z5870,Z991,Z991⟩,⟨Z2073,(R (R Z7510 u24 24) u88 88),Z2073,Z2073⟩,Z3026,(R Z4493 u48 48)⟩,⟨⟨Z1307,(R (R Z6356 u24 24) u88 88),Z1307,Z1307⟩,⟨(R u113 Z2510 113),Z7770,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3294,(R Z4844 u48 48)⟩⟩,⟨⟨⟨(R u14 Z249 14),Z5496,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1530 93),Z6666,(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2680,Z3614⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),(R Z5741 u62 62),(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨Z1830,(R (R Z6973 u24 24) u88 88),Z1830,Z1830⟩,Z2874,Z4254⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z6024 u68 68),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z2209,(R (R (R Z7638 u24 24) u88 88) u92 92),Z2209,Z2209⟩,Z3049,Z4568⟩,⟨⟨(R (R Z1356 u74 74) u92 92),Z6444,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,(R u49 Z2528 49),Z3311,(R Z4883 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5345 u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1411 u75 75) u92 92),(R (R Z6488 u24 24) u88 88),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,(R u49 Z2579 49),Z3359⟩,⟨⟨(R u39 Z310 39),(R Z5580 u48 48),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1594 93),(R (R Z6771 u68 68) u75 75),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2775,Z3765⟩,⟨⟨Z926,Z5787,Z926,Z926⟩,⟨Z1956,(R Z7119 u92 92),Z1956,Z1956⟩,Z2950,(R Z4350 u48 48)⟩,⟨⟨Z1140,(R Z6180 u74 74),Z1140,Z1140⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z7678 u24 24) u88 88),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,(R u108 Z3095 108),(R Z4696 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5398 u42 42) u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1474 29),Z6540,(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2628,Z3465⟩,⟨⟨Z366,(R Z5658 u48 48),Z366,Z366⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6833 u68 68) u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u39 Z2807 39),Z3854⟩,⟨⟨Z969,(R Z5854 u48 48),Z969,Z969⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u47 47),(R Z7371 u75 75),(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R u39 (R Z1999 u37 37) 39) u47 47)⟩,Z2992,Z4422⟩,⟨⟨(R Z1197 u88 88),(R Z6258 u75 75),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2420 109),(R (R Z7731 u64 64) u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R (R Z3237 u47 47) u61 61),Z4795⟩⟩,⟨⟨⟨Z160,Z5454,Z160,Z160⟩,⟨(R u93 Z1497 93),Z6596,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2667,Z3540⟩,⟨⟨(R u15 Z531 15),Z5704,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1812 u103 103),(R Z6872 u68 68),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2843,Z3990⟩,⟨⟨Z998,(R Z5980 u68 68),Z998,Z998⟩,⟨(R Z2078 u103 103),Z7534,(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3032,(R Z4506 u62 62)⟩,⟨⟨Z1316,(R (R Z6404 u24 24) u88 88),Z1316,Z1316⟩,⟨(R u113 Z2514 113),(R Z7786 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3298,(R Z4852 u42 42)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5501 u48 48) u62 62),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1553,(R Z6688 u64 64),Z1553,Z1553⟩,(R u113 Z2719 113),Z3618⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5745 u48 48) u62 62),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1839 u44 44),(R (R Z6978 u24 24) u88 88),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2883,(R Z4278 u38 38)⟩,⟨⟨(R u29 Z1056 29),Z6046,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u108 Z2220 108),(R (R Z7643 u24 24) u88 88),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3054,(R Z4584 u62 62)⟩,⟨⟨Z1360,(R (R (R Z6452 u24 24) u88 88) u92 92),Z1360,Z1360⟩,(R u49 Z2532 49),Z3316,(R Z4889 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5358 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1417,(R Z6500 u92 92),Z1417,Z1417⟩,(R u49 Z2590 49),Z3392⟩,⟨⟨Z329,(R Z5603 u48 48),Z329,Z329⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z6806 u24 24) u68 68) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2779,Z3794⟩,⟨⟨Z931,(R Z5806 u38 38),Z931,Z931⟩,⟨Z1966,(R Z7151 u64 64),Z1966,Z1966⟩,Z2975,(R Z4362 u62 62)⟩,⟨⟨(R Z1145 u88 88),(R Z6196 u74 74),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u108 Z2289 108),(R Z7688 u92 92),(R u108 Z2289 108),(R u108 Z2289 108)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4702 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5409 u48 48),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1485 93),Z6554,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2647,Z3495⟩,⟨⟨(R u80 Z381 80),(R (R Z5675 u38 38) u48 48),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6839 u68 68),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z2820,Z3864⟩,⟨⟨Z979,Z5859,Z979,Z979⟩,⟨(R u39 Z2036 39),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u39 Z2036 39),(R u39 Z2036 39)⟩,Z2996,(R Z4451 u48 48)⟩,⟨⟨Z1254,(R Z6276 u75 75),Z1254,Z1254⟩,⟨(R u108 (R u80 Z2480 80) 108),Z7739,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3258,Z4816⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5467,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1501 29),Z6608,(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2672,Z3572⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5714,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1817 u103 103),(R (R Z6889 u24 24) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z2864 u24 24) u64 64),Z4011⟩,⟨⟨Z1005,(R (R Z5988 u68 68) u92 92),Z1005,Z1005⟩,⟨(R u109 Z2116 109),(R (R Z7575 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3038,(R Z4527 u42 42)⟩,⟨⟨Z1327,Z6416,Z1327,Z1327⟩,⟨(R u113 Z2518 113),Z7806,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3302,(R Z4861 u42 42)⟩⟩,⟨⟨⟨Z285,(R Z5527 u48 48),Z285,Z285⟩,⟨(R u29 Z1557 29),Z6704,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2757 u38 38),Z3633⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5751,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1847,Z7014,Z1847,Z1847⟩,(R Z2890 u88 88),(R Z4296 u48 48)⟩,⟨⟨(R u93 Z1077 93),(R Z6058 u92 92),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2241 u75 75),(R (R Z7652 u24 24) u88 88),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R Z3074 u64 64),(R Z4608 u38 38)⟩,⟨⟨Z1370,(R (R Z6460 u24 24) u88 88),Z1370,Z1370⟩,(R u113 Z2552 113),Z3320,(R Z4897 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5314,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1384,(R (R Z6474 u24 24) u88 88),Z1384,Z1384⟩,(R u113 Z2557 113),Z3335⟩,⟨⟨(R Z295 u78 78),Z5547,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1568 29),(R (R Z6720 u68 68) u92 92),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2768,Z3656⟩,⟨⟨Z906,(R Z5771 u42 42),Z906,Z906⟩,⟨Z1856,(R (R Z7110 u24 24) u88 88),Z1856,Z1856⟩,(R u113 Z2921 113),Z4318⟩,⟨⟨Z1112,Z6090,Z1112,Z1112⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z7662 u24 24) u88 88),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,(R u108 Z3081 108),(R (R Z4656 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5373 u38 38),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1426,(R Z6520 u92 92),Z1426,Z1426⟩,(R u113 Z2605 113),Z3427⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z5638 u48 48),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u80 Z1648 80),(R (R (R Z6821 u24 24) u68 68) u88 88),(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2785,Z3813⟩,⟨⟨Z941,(R (R Z5838 u42 42) u48 48),Z941,Z941⟩,⟨(R Z1975 u110 110),(R (R (R Z7320 u24 24) u75 75) u88 88),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2984,(R Z4394 u42 42)⟩,⟨⟨(R Z1171 u24 24),(R Z6238 u75 75),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2322 109),(R Z7700 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3207 u110 110),(R Z4707 u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5426 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1490 93),(R Z6568 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2653,Z3505⟩,⟨⟨(R u1 Z408 1),Z5694,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1760,(R Z6848 u68 68),Z1760,Z1760⟩,Z2835,Z3881⟩,⟨⟨Z986,(R Z5867 u48 48),Z986,Z986⟩,⟨Z2069,(R (R Z7507 u24 24) u88 88),Z2069,Z2069⟩,Z3009,Z4470⟩,⟨⟨(R u93 Z1292 93),Z6350,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u113 Z2507 113),Z7757,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3291,(R Z4833 u48 48)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5476 u38 38) u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6626 u64 64),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,Z2677,Z3595⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z5738 u48 48),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1824,(R (R Z6959 u24 24) u88 88),Z1824,Z1824⟩,Z2869,(R Z4032 u48 48)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z6008 u68 68),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u108 Z2176 108),(R (R (R Z7634 u24 24) u88 88) u92 92),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3046,(R Z4546 u62 62)⟩,⟨⟨Z1342,Z6434,Z1342,Z1342⟩,⟨(R u49 Z2524 49),(R Z7842 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3308,Z4867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5335 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1408 u92 92),(R (R Z6482 u24 24) u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u49 Z2576 49),Z3352⟩,⟨⟨Z300,(R Z5577 u48 48),Z300,Z300⟩,⟨(R u93 Z1583 93),(R (R (R Z6753 u68 68) u74 74) u92 92),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2772,Z3719⟩,⟨⟨Z922,(R Z5782 u48 48),Z922,Z922⟩,⟨(R u109 Z1905 109),(R (R Z7116 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2934 113),(R Z4336 u38 38)⟩,⟨⟨(R Z1118 u24 24),(R (R Z6122 u24 24) u88 88),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z7673 u24 24) u88 88),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3089,(R Z4676 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5381,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1468 29),(R (R Z6532 u64 64) u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2615 113),Z3462⟩,⟨⟨Z354,(R Z5646 u48 48),Z354,Z354⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6829 u68 68) u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u39 Z2795 39),Z3829⟩,⟨⟨Z960,(R (R Z5846 u42 42) u48 48),Z960,Z960⟩,⟨(R u39 Z1987 39),(R Z7354 u75 75),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2989,Z4410⟩,⟨⟨Z1193,(R (R (R Z6248 u24 24) u75 75) u88 88),Z1193,Z1193⟩,⟨(R u109 Z2326 109),(R Z7708 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64),Z4787⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5438 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1494 93),Z6580,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2663,Z3528⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z5700 u48 48) u62 62),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1765,(R Z6857 u68 68),Z1765,Z1765⟩,(R Z2839 u103 103),Z3885⟩,⟨⟨Z992,(R (R Z5964 u68 68) u74 74),Z992,Z992⟩,⟨Z2075,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2075,Z2075⟩,Z3029,(R Z4495 u48 48)⟩,⟨⟨Z1310,(R Z6360 u92 92),Z1310,Z1310⟩,⟨(R u113 Z2511 113),Z7774,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3295,Z4845⟩⟩,⟨⟨⟨(R u14 Z255 14),Z5498,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1531 93),Z6668,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2682 49),Z3615⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5742,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1831,(R (R Z6974 u24 24) u88 88),Z1831,Z1831⟩,Z2877,Z4262⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R Z6028 u64 64) u68 68),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R (R (R Z2210 u41 41) u44 44) u47 47),(R (R (R Z7639 u24 24) u88 88) u92 92),(R (R (R Z2210 u41 41) u44 44) u47 47),(R (R (R Z2210 u41 41) u44 44) u47 47)⟩,Z3050,(R Z4571 u48 48)⟩,⟨⟨(R (R Z1357 u74 74) u92 92),(R Z6446 u64 64),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,(R u49 Z2529 49),Z3313,(R (R Z4884 u42 42) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5347 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1412 u75 75),(R (R (R Z6490 u24 24) u64 64) u88 88),(R Z1412 u75 75),(R Z1412 u75 75)⟩,(R u49 Z2587 49),Z3372⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z5593 u48 48),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1606,(R (R Z6773 u68 68) u75 75),Z1606,Z1606⟩,Z2776,Z3773⟩,⟨⟨Z927,(R (R (R Z5797 u38 38) u42 42) u48 48),Z927,Z927⟩,⟨Z1957,(R Z7120 u92 92),Z1957,Z1957⟩,Z2961,(R Z4351 u48 48)⟩,⟨⟨(R Z1142 u88 88),(R (R (R Z6186 u24 24) u74 74) u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z7680 u24 24) u88 88),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,(R Z3100 u92 92),(R Z4697 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5403 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1477 29),Z6546,(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2633,Z3488⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5660,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1712,(R (R Z6834 u68 68) u92 92),Z1712,Z1712⟩,Z2815,Z3857⟩,⟨⟨Z970,(R (R Z5855 u48 48) u62 62),Z970,Z970⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R Z7376 u64 64) u75 75),(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R u39 (R Z2001 u37 37) 39) u47 47)⟩,Z2993,Z4426⟩,⟨⟨(R Z1198 u88 88),(R Z6262 u75 75),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z7732 u64 64) u92 92),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3242,Z4803⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5458,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1498 93),(R Z6598 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2669,Z3542⟩,⟨⟨(R Z536 u12 12),(R Z5707 u62 62),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1813 u103 103),(R (R Z6873 u64 64) u68 68),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2846,Z3998⟩,⟨⟨Z999,(R (R (R Z5982 u24 24) u68 68) u88 88),Z999,Z999⟩,⟨(R Z2080 u103 103),(R (R (R Z7567 u24 24) u88 88) u92 92),(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z3034,Z4510⟩,⟨⟨Z1321,(R Z6408 u92 92),Z1321,Z1321⟩,⟨(R u113 Z2515 113),Z7788,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3299,Z4855⟩⟩,⟨⟨⟨Z276,(R Z5502 u48 48),Z276,Z276⟩,⟨(R u29 Z1554 29),Z6692,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2731,Z3619⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5746 u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1843 u44 44),(R (R Z6979 u24 24) u88 88),(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z2887,(R Z4293 u48 48)⟩,⟨⟨(R u29 Z1057 29),Z6050,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u108 Z2223 108),(R (R Z7644 u24 24) u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3056,Z4588⟩,⟨⟨Z1362,(R (R Z6454 u24 24) u88 88),Z1362,Z1362⟩,(R u113 Z2549 113),Z3317,(R Z4894 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5360,Z35,Z35⟩,⟨Z1418,(R Z6502 u92 92),Z1418,Z1418⟩,(R u49 Z2591 49),Z3393⟩,⟨⟨Z332,Z5604,Z332,Z332⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6817 u64 64) u68 68),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2780,Z3795⟩,⟨⟨Z932,(R (R Z5807 u38 38) u48 48),Z932,Z932⟩,⟨Z1969,(R (R (R Z7203 u24 24) u74 74) u88 88),Z1969,Z1969⟩,Z2978,Z4366⟩,⟨⟨(R Z1147 u88 88),(R Z6212 u74 74),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2318 109),(R Z7689 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4703 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5410 u48 48) u62 62),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1486 93),Z6560,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2648,Z3496⟩,⟨⟨Z383,(R Z5679 u38 38),Z383,Z383⟩,⟨Z1749,(R Z6842 u68 68),Z1749,Z1749⟩,Z2822,Z3866⟩,⟨⟨Z980,(R Z5863 u48 48),Z980,Z980⟩,⟨(R u39 Z2037 39),(R (R Z7502 u24 24) u88 88),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z2998,(R Z4452 u48 48)⟩,⟨⟨(R u29 Z1255 29),(R Z6278 u75 75),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u80 Z2481 80),(R Z7740 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3259,(R Z4821 u48 48)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5468 u48 48),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1502 29),Z6614,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2673,Z3575⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z5719 u38 38),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1818,(R Z6890 u92 92),Z1818,Z1818⟩,(R (R Z2865 u24 24) u64 64),(R Z4016 u38 38)⟩,⟨⟨Z1009,(R Z5992 u68 68),Z1009,Z1009⟩,⟨(R u109 Z2121 109),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3042,(R Z4535 u48 48)⟩,⟨⟨Z1328,Z6420,Z1328,Z1328⟩,⟨(R u113 Z2519 113),(R Z7807 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3303,(R Z4863 u48 48)⟩⟩,⟨⟨⟨Z286,Z5529,Z286,Z286⟩,⟨(R u29 Z1564 29),(R Z6706 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2759 u38 38) u62 62),Z3639⟩,⟨⟨Z883,(R (R Z5756 u38 38) u48 48),Z883,Z883⟩,⟨(R u108 Z1849 108),(R Z7015 u64 64),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R Z2891 u88 88),(R Z4306 u62 62)⟩,⟨⟨(R u93 Z1082 93),Z6062,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z2269 108),(R (R Z7654 u24 24) u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R (R Z3077 u44 44) u64 64),(R (R Z4616 u38 38) u62 62)⟩,⟨⟨Z1376,(R (R Z6462 u24 24) u88 88),Z1376,Z1376⟩,(R u113 Z2553 113),Z3325,Z4898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5322 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1385,(R (R Z6476 u24 24) u88 88),Z1385,Z1385⟩,(R u113 Z2558 113),Z3337⟩,⟨⟨(R Z297 u78 78),(R (R Z5554 u38 38) u48 48),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z6725 u68 68),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,Z2769,Z3680⟩,⟨⟨Z907,(R Z5779 u48 48),Z907,Z907⟩,⟨(R u108 Z1858 108),(R (R Z7112 u24 24) u88 88),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u113 Z2927 113),Z4322⟩,⟨⟨Z1114,Z6094,Z1114,Z1114⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z7663 u24 24) u88 88),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3083,(R (R Z4666 u42 42) u62 62)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5377 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1428,(R Z6524 u92 92),Z1428,Z1428⟩,(R u113 Z2612 113),Z3451⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z5643 u48 48),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R (R Z6823 u24 24) u68 68) u88 88),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,Z2787,Z3817⟩,⟨⟨Z945,(R (R Z5843 u42 42) u48 48),Z945,Z945⟩,⟨(R Z1976 u110 110),(R Z7324 u75 75),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2985,(R Z4401 u48 48)⟩,⟨⟨(R Z1172 u24 24),(R Z6242 u75 75),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2323 109),(R Z7703 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3208 u110 110),(R Z4708 u48 48)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5433,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1491 93),Z6570,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2654,Z3506⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z5697,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1761,(R Z6850 u68 68),Z1761,Z1761⟩,(R Z2836 u103 103),Z3882⟩,⟨⟨Z988,(R (R Z5868 u48 48) u62 62),Z988,Z988⟩,⟨Z2070,(R (R Z7508 u24 24) u88 88),Z2070,Z2070⟩,Z3018,Z4476⟩,⟨⟨(R u93 Z1293 93),Z6352,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2508 113),(R Z7758 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3292,Z4834⟩⟩,⟨⟨⟨Z244,(R (R Z5489 u42 42) u48 48),Z244,Z244⟩,⟨(R u93 Z1527 93),(R Z6628 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2678,Z3596⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5739,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1825,(R (R (R Z6971 u24 24) u88 88) u92 92),Z1825,Z1825⟩,Z2871,Z4038⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z6016 u68 68),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R (R Z7635 u24 24) u88 88) u92 92),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3047,Z4550⟩,⟨⟨(R (R Z1354 u74 74) u92 92),Z6436,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u49 Z2525 49),(R Z7852 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3309,(R (R Z4871 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5340,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1409 u75 75) u92 92),(R (R Z6484 u24 24) u88 88),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,(R u49 Z2577 49),Z3355⟩,⟨⟨(R u15 Z308 15),(R Z5578 u48 48),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u93 Z1590 93),(R (R Z6769 u68 68) u75 75),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2773,Z3756⟩,⟨⟨Z923,Z5783,Z923,Z923⟩,⟨(R u109 Z1906 109),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2942,(R Z4342 u42 42)⟩,⟨⟨(R Z1119 u24 24),(R (R Z6124 u24 24) u88 88),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z2282 108),(R (R Z7674 u24 24) u88 88),(R u108 Z2282 108),(R u108 Z2282 108)⟩,(R u108 Z3090 108),(R Z4694 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5385 u38 38) u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1470 29),Z6536,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2616 113),Z3463⟩,⟨⟨Z357,Z5653,Z357,Z357⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6830 u68 68) u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2796,Z3830⟩,⟨⟨Z967,(R (R Z5850 u42 42) u62 62),Z967,Z967⟩,⟨(R u39 Z1996 39),(R Z7356 u75 75),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2990,(R Z4414 u62 62)⟩,⟨⟨(R Z1195 u88 88),(R (R Z6252 u75 75) u92 92),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7710 u92 92),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),Z4793⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5448,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1495 93),Z6592,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2664,Z3533⟩,⟨⟨(R u15 Z524 15),(R Z5701 u48 48),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u39 Z1770 39),(R Z6861 u68 68),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2840,Z3886⟩,⟨⟨Z993,(R (R Z5968 u68 68) u75 75),Z993,Z993⟩,⟨Z2076,(R (R Z7521 u64 64) u92 92),Z2076,Z2076⟩,Z3030,(R Z4496 u48 48)⟩,⟨⟨Z1311,Z6392,Z1311,Z1311⟩,⟨(R u113 Z2512 113),(R Z7775 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3296,Z4846⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z5499 u48 48),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1533 93),(R Z6672 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2708 113),Z3616⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5743 u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1834,(R (R Z6976 u24 24) u88 88),Z1834,Z1834⟩,Z2878,Z4265⟩,⟨⟨Z1042,Z6030,Z1042,Z1042⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R (R Z7641 u24 24) u88 88) u92 92),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3051,(R Z4572 u48 48)⟩,⟨⟨(R Z1358 u74 74),(R Z6448 u64 64),(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u49 Z2530 49),Z3314,(R Z4885 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5350 u62 62),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1414,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1414,Z1414⟩,(R u49 Z2588 49),Z3373⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z5595,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z6794 u24 24) u68 68) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2777,Z3774⟩,⟨⟨Z929,(R (R Z5798 u38 38) u42 42),Z929,Z929⟩,⟨Z1962,(R Z7126 u92 92),Z1962,Z1962⟩,(R Z2970 u42 42),(R Z4352 u48 48)⟩,⟨⟨(R Z1143 u88 88),(R (R Z6192 u74 74) u92 92),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4699 u48 48)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z5407,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6548,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,Z2645,Z3489⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5662,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z6837 u68 68) u92 92),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z2817,Z3860⟩,⟨⟨Z971,(R Z5856 u48 48),Z971,Z971⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z7387 u64 64) u75 75),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,Z2994,(R Z4449 u48 48)⟩,⟨⟨(R Z1199 u88 88),(R Z6270 u75 75),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2478 108),Z7735,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3243,(R Z4808 u48 48)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5459 u48 48),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1499 93),(R Z6600 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2670,Z3563⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5710 u42 42),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1814 u103 103),(R Z6875 u68 68),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2852,Z4002⟩,⟨⟨Z1003,(R (R (R Z5984 u24 24) u68 68) u88 88),Z1003,Z1003⟩,⟨(R Z2081 u103 103),(R (R Z7570 u24 24) u88 88),(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z3035,Z4512⟩,⟨⟨Z1322,Z6412,Z1322,Z1322⟩,⟨(R u113 Z2516 113),Z7792,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3300,(R Z4857 u62 62)⟩⟩,⟨⟨⟨Z277,(R Z5516 u48 48),Z277,Z277⟩,⟨(R u29 Z1555 29),Z6694,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2734,Z3620⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5747,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1845,(R (R (R Z6981 u24 24) u64 64) u88 88),Z1845,Z1845⟩,(R Z2888 u88 88),(R Z4294 u48 48)⟩,⟨⟨(R u93 Z1070 93),(R (R Z6054 u24 24) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2229,(R (R Z7646 u24 24) u88 88),Z2229,Z2229⟩,Z3061,(R (R Z4603 u38 38) u48 48)⟩,⟨⟨Z1368,(R (R Z6456 u24 24) u88 88),Z1368,Z1368⟩,(R u113 Z2550 113),Z3318,(R Z4895 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5361 u62 62),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1420,(R Z6510 u92 92),Z1420,Z1420⟩,(R u113 Z2602 113),Z3395⟩,⟨⟨(R Z347 u79 79),(R Z5612 u48 48),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2781,Z3799⟩,⟨⟨Z933,(R (R Z5808 u38 38) u48 48),Z933,Z933⟩,⟨(R Z1971 u110 110),(R (R (R (R Z7227 u24 24) u74 74) u88 88) u92 92),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2979,Z4370⟩,⟨⟨Z1148,(R Z6220 u74 74),Z1148,Z1148⟩,⟨(R u109 Z2319 109),(R Z7691 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3195,(R (R Z4704 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5411 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1487 93),Z6562,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2650,Z3498⟩,⟨⟨(R u80 Z388 80),(R (R Z5688 u42 42) u48 48),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1750,(R Z6843 u68 68),Z1750,Z1750⟩,Z2828,Z3868⟩,⟨⟨Z983,(R (R Z5864 u48 48) u62 62),Z983,Z983⟩,⟨(R u39 Z2040 39),(R (R Z7503 u24 24) u88 88),(R u39 Z2040 39),(R u39 Z2040 39)⟩,Z2999,Z4458⟩,⟨⟨(R u93 Z1281 93),(R Z6280 u75 75),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u49 Z2490 49),Z7742,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3260,Z4822⟩⟩,⟨⟨⟨(R Z167 u12 12),Z5469,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6618,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,Z2674,Z3581⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R Z5720 u38 38) u48 48),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1819,(R Z6900 u64 64),Z1819,Z1819⟩,(R (R Z2866 u24 24) u64 64),(R Z4022 u42 42)⟩,⟨⟨(R Z1011 u24 24),(R Z5996 u68 68),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u109 Z2122 109),(R (R Z7587 u64 64) u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3043,(R Z4536 u48 48)⟩,⟨⟨Z1329,Z6426,Z1329,Z1329⟩,⟨(R u113 Z2521 113),(R Z7817 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3304,Z4864⟩⟩,⟨⟨⟨Z289,Z5531,Z289,Z289⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z6708 u64 64),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,Z2762,Z3641⟩,⟨⟨Z894,(R Z5758 u38 38),Z894,Z894⟩,⟨Z1850,(R (R (R Z7056 u24 24) u75 75) u88 88),Z1850,Z1850⟩,(R Z2892 u88 88),Z4310⟩,⟨⟨(R u93 Z1083 93),Z6066,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z2270 108),(R (R Z7657 u24 24) u88 88),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R (R Z3078 u44 44) u64 64),(R Z4618 u38 38)⟩,⟨⟨Z1380,(R (R Z6464 u24 24) u88 88),Z1380,Z1380⟩,(R u113 Z2554 113),Z3327,(R Z4899 u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21653 ok21653)
