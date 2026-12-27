import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s37945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 57349) (lf 57349)) (node (lf 319523) (lf 7896125283639350624284) (lf 319523) (lf 319523)) (node (lf 1026932878649892996) (lf 8265060184905422045248) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 106994141370981130044981282) (lf 1152999579059339272) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454313395251101828) (lf 963865983540813870) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315234859) (lf 9298113863140357341214) (lf 7315234859) (lf 7315234859)) (node (lf 114912724033677) (lf 1130537656016338952) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 9076861010750892507148) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5435957263) (lf 7822176171160722800656) (lf 5435957263) (lf 5435957263)) (node (lf 1499191) (lf 7895990184446622285868) (lf 1499191) (lf 1499191)) (node (lf 102762974708232082422267924) (lf 1071941933398343700) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986667575) (lf 9076734934150581715000) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282224791) (lf 6715326497336932417564) (lf 12282224791) (lf 12282224791)) (node (lf 2056371) (lf 7822338317239982850094) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 140754334285892) (lf 2056413) (lf 2056413)) (lf 3178773))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 125356406571140) (lf 7084306415907579953182) (lf 125356406571140) (lf 125356406571140)) (node (lf 57730333745221) (lf 7896161336625625464904) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443580645) (lf 9002893888271801679880) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217707533) (lf 1008911876090257472) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105872015) (lf 6641611585233067819048) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712271) (lf 972862741059141644) (lf 1712271) (lf 1712271)) (node (lf 16040943791) (lf 7969930266636251168782) (lf 16040943791) (lf 16040943791))) (node (node (lf 936828446616682632) (lf 7379481334988652527632) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7010591510958326464662) (lf 7527136367765052981292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834291348) (lf 1130538756467507222) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852466233) (lf 8560226106682844512324) (lf 7852466233) (lf 7852466233))) (node (node (lf 14564139159) (lf 9297915703657241051164) (lf 14564139159) (lf 14564139159)) (node (lf 12953559213) (lf 7379562419573154644020) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 1130533263338471512) (lf 6510321693) (lf 6510321693)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 1035923583082487942) (lf 7084333437505344225310) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638143177) (lf 117661971955796) (lf 15638143177) (lf 15638143177)) (node (lf 16577798375) (lf 9076861008551869251592) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 16912449603) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3020234769) (lf 7084369471799921393704) (lf 3020234769) (lf 3020234769)) (node (lf 14027432137) (lf 698140415144149006) (lf 14027432137) (lf 14027432137)) (node (lf 140753462198504) (lf 1153040261795479572) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10182981059645553156114) (lf 7527091316375616405520) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4362543145) (lf 8265096202707324796972) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002144061571222) (lf 140748629696550) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224653533) (lf 8707836094666878156880) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269907) (lf 7527055294175667142684) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 116560312827956) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 1130537662727225452) (lf 16980353181) (lf 16980353181)) (lf 3522875))) (node (node (node (lf 40134926016521) (lf 711654505380560924) (lf 40134926016521) (lf 40134926016521)) (node (lf 15637749927) (lf 7379562407478526738462) (lf 15637749927) (lf 15637749927)) (node (lf 1663115) (lf 1130494775062216712) (lf 1663115) (lf 1663115)) (node (lf 15638012073) (lf 9076626823570268815372) (lf 15638012073) (lf 15638012073))) (node (node (lf 9731956871) (lf 6420178585559972954128) (lf 9731956871) (lf 9731956871)) (node (lf 11363716799950966136882) (lf 112161460944936) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5839167571) (lf 1071941932995690510) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 7969930279830390702118) (lf 8389566517) (lf 8389566517))) (node (node (lf 117108525670533) (lf 8265060158517142978576) (lf 117108525670533) (lf 117108525670533)) (node (lf 1007677) (lf 7379517380278345973806) (lf 1007677) (lf 1007677)) (node (lf 123709622509769) (lf 1130517868833275972) (lf 123709622509769) (lf 123709622509769)) (node (lf 3416479) (lf 9076897081329353392216) (lf 3416479) (lf 3416479))) (node (node (lf 10671546511) (lf 8264961085922410414108) (lf 10671546511) (lf 10671546511)) (node (lf 46734412128261) (lf 9298077847537477845046) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457315920) (lf 8559919828922833928200) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440973)))) (node (node (node (node (lf 155655) (lf 3375457) (lf 155655) (lf 155655)) (node (lf 11611218053) (lf 7896161312436369653788) (lf 11611218053) (lf 11611218053)) (node (lf 1892553) (lf 8265096213702441074752) (lf 1892553) (lf 1892553)) (node (lf 1925351) (lf 7674593206973476683784) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 1008905279020490804) (lf 11476770955) (lf 11476770955)) (node (lf 15906218155) (lf 123155906297886) (lf 15906218155) (lf 15906218155)) (node (lf 121509793800333) (lf 140754333794312) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484301) (lf 6789149494732342476814) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957257) (lf 6420241635954756255760) (lf 5435957257) (lf 5435957257)) (node (lf 65424767508503) (lf 7527082324569524437036) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 1130504671606538262) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805928259766) (lf 8781623057767711047736) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14429905047) (lf 7822131141761518780444) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150015983770) (lf 7896161322331974303790) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 1130531063778312272) (lf 2056415) (lf 2056415)) (lf 3211543))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 9297915704756752678942) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852041) (lf 123158724870216) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676933) (lf 8560226073697495678984) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743115) (lf 13422362691) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 7527055300772736909352) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1958111) (lf 1062934733606715404) (lf 1958111) (lf 1958111)) (node (lf 16040943791) (lf 9076734911060837531662) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 8264925050528321617936) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 9298023798844391161900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12617996333166656897046) (lf 1130511269750145062) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1693417238545760312) (lf 8560262135479863541828) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12416360585) (lf 6715389547731715719196) (lf 12416360585) (lf 12416360585)) (node (lf 16980091061) (lf 8265006135112823734324) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 1130538760896692312) (lf 8389369933) (lf 8389369933)) (lf 3309863))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 3825541159) (lf 8264925058224903012382) (lf 3825541159) (lf 3825541159)) (node (lf 128107132035269) (lf 123159664394326) (lf 128107132035269) (lf 128107132035269)) (node (lf 1958119) (lf 7674485122781442850828) (lf 1958119) (lf 1958119))) (node (node (lf 7527046286980775231620) (lf 6420169578360718196752) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369129474180055056) (lf 100066832859176) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 15101206729) (lf 828747553117241358) (lf 15101206729) (lf 15101206729)) (node (lf 140753327947984) (lf 8560226081394077073430) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 12147925139) (lf 100065222246416) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 9298122878036193493036) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 936849887965347896) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513899808129212) (lf 8707908152260916215888) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10478164998020038606868) (lf 9297942725255005323292) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581121) (lf 123157382692916) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 1130537662861443182) (lf 6510338079) (lf 6510338079)) (lf 3440961))) (node (node (node (lf 9740205152082650513412) (lf 963857187447791646) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15637881001) (lf 9298023791147809767454) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 1130511267736879112) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 8560172032700990390284) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 7379409277394614468624) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025331) (lf 116559507521576) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 1107970730014720014) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 8560262118987189125158) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238650327059) (lf 8265096187314162008080) (lf 30238650327059) (lf 30238650327059)) (node (lf 94905178124558540946620442) (lf 8264961095818015064110) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564368585) (lf 1130522266879852612) (lf 14564368585) (lf 14564368585)) (node (lf 3383707) (lf 9076897090125446414440) (lf 3383707) (lf 3383707))) (node (node (lf 12953313437) (lf 7527136358968959959068) (lf 12953313437) (lf 12953313437)) (node (lf 97926681115941660810297348) (lf 116560447045686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305049) (lf 5460875831733246869512) (lf 15101305049) (lf 15101305049)) (lf 3260753)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 15369314437) (lf 9298122869240100470812) (lf 15369314437) (lf 15369314437)) (node (lf 1892567) (lf 9298122889031309770816) (lf 1892567) (lf 1892567)) (node (lf 1876069) (lf 7231952413996934955016) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 12214255651) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763674252) (lf 6715389554328785485864) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707800064226900869260) (lf 698140415009931276) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 7674674275065304383502) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697059469) (lf 7379472327789397770256) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107957927) (lf 98967589650476) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 1130517865746268182) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913385) (lf 9003056044246666379320) (lf 7986913385) (lf 7986913385))) (node (node (lf 7896026205551422750854) (lf 6346436651858344083484) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 117659421818926) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 1098992668690514000) (lf 1728667) (lf 1728667)) (lf 3440925))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 96218610196615) (lf 6715389548831227346974) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485861384) (lf 9298113888429124780108) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876165) (lf 1153035862943596552) (lf 1876165) (lf 1876165))) (node (node (lf 112711552835723) (lf 1135019264605519907) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 9297942731852075089960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 1098963530625744908) (lf 1712209) (lf 1712209)) (node (lf 17248936169) (lf 1153040261392826382) (lf 17248936169) (lf 17248936169))) (node (node (lf 29139004465171) (lf 7379508356586416799760) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772813353) (lf 9298059827641410191404) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967054551) (lf 1044926383417786406) (lf 14967054551) (lf 14967054551)) (node (lf 2056427) (lf 1153040265016705092) (lf 2056427) (lf 2056427))) (node (node (lf 1777801) (lf 7822194192156302082076) (lf 1777801) (lf 1777801)) (node (lf 1564735) (lf 9298059832039456702516) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1071984265065775208) (lf 15101305037) (lf 15101305037)) (lf 3244337))) (node (node (node (lf 1122439) (lf 819734301515366416) (lf 1122439) (lf 1122439)) (node (lf 57728185999399) (lf 7527082316872943042590) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311039013001) (lf 1130480481410842632) (lf 119311039013001) (lf 119311039013001)) (node (lf 1892519) (lf 1153003977374351372) (lf 1892519) (lf 1892519))) (node (node (lf 17043571204103) (lf 7379400270195359711248) (lf 17043571204103) (lf 17043571204103)) (node (lf 12148170899) (lf 105564391079976) (lf 12148170899) (lf 12148170899)) (node (lf 15101206673) (lf 936833944174329870) (lf 15101206673) (lf 15101206673)) (node (lf 16443662547) (lf 9076861016248450646038) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283283) (lf 8265006115321614434320) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288703145) (lf 138550008840236) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287332425) (lf 1130531062167699512) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304157438144) (lf 9076861048134287851600) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 14832345229) (lf 7527082315773431414812) (lf 14832345229) (lf 14832345229)) (node (lf 17248559289) (lf 7822284278442500816950) (lf 17248559289) (lf 17248559289)) (node (lf 1827031) (lf 1130538762775740532) (lf 1827031) (lf 1827031)) (lf 3178821))) (node (node (node (lf 92918464454791) (lf 11274838056) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745468587) (lf 7896107270340352737310) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 1130522262853320712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 8707800028486463782924) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745353871) (lf 9297870661063897497616) (lf 11745353871) (lf 11745353871)) (node (lf 12685090997) (lf 9298167911833444024360) (lf 12685090997) (lf 12685090997)) (node (lf 1744981) (lf 1130504671472320532) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 9076861025044543668262) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832446984199) (lf 117657408552976) (lf 47832446984199) (lf 47832446984199)) (node (lf 1548443) (lf 7896071250339426730030) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 1130533261996294212) (lf 761939) (lf 761939)) (node (lf 3260681) (lf 9076897092324469669996) (lf 3260681) (lf 3260681))) (node (node (lf 1843359) (lf 9298023790048298139676) (lf 1843359) (lf 1843359)) (node (lf 112713432342661) (lf 7527172407557188288576) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101272273) (lf 7231763262812585050120) (lf 15101272273) (lf 15101272273)) (lf 3490133)))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 98967590600836) (lf 6346436652957855711262) (lf 98967590600836) (lf 98967590600836)) (node (lf 1646665) (lf 138551351017536) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 1153022668803866632) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957888523) (lf 918839882200670272) (lf 24740957888523) (lf 24740957888523)) (node (lf 7449468943) (lf 7822194198753371848744) (lf 7449468943) (lf 7449468943)) (node (lf 1712331) (lf 1130504670935449612) (lf 1712331) (lf 1712331)) (node (lf 1648378493627318318) (lf 8781478919489890746382) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9731940489) (lf 9297933711458680799248) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 8264961094718503436332) (lf 135801968418983) (lf 135801968418983)) (node (lf 8117540287063797563540) (lf 1062934734277804054) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986815033) (lf 9076897063737167347768) (lf 7986815033) (lf 7986815033))) (node (node (lf 1237129) (lf 7379454319987958022172) (lf 1237129) (lf 1237129)) (node (lf 4094009373) (lf 7379517383576880857140) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 140751448268880) (lf 1810525) (lf 1810525)) (lf 3359007))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 100617059360903) (lf 7822194193255813709854) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490495625) (lf 9298167931624653324364) (lf 13490495625) (lf 13490495625)) (node (lf 7047274535) (lf 1153040260990173192) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049477) (lf 1135024762163740707) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362461225) (lf 7822230227550390878248) (lf 4362461225) (lf 4362461225)) (node (lf 53331750363153) (lf 140746883817484) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906709713) (lf 7969822183543728963604) (lf 15906709713) (lf 15906709713))) (node (node (lf 46731190509573) (lf 9297969740255699828752) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825655849) (lf 8265060173910305767468) (lf 3825655849) (lf 3825655849)) (node (lf 14430134423) (lf 1071947981182058534) (lf 14430134423) (lf 14430134423)) (node (lf 14020088513050138345532) (lf 1153049061109858372) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 237595) (lf 6641611578635998052380) (lf 237595) (lf 237595)) (node (lf 4228309023) (lf 9298077846437966217268) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 140754334580840) (lf 16980353237) (lf 16980353237)) (lf 3424567))) (node (node (node (lf 11208417415) (lf 1008885487811190800) (lf 11208417415) (lf 11208417415)) (node (lf 7046766601) (lf 7084369466302363254814) (lf 7046766601) (lf 7046766601)) (node (lf 1679563) (lf 1130484879457419272) (lf 1679563) (lf 1679563)) (node (lf 15638257865) (lf 7674674273965792755724) (lf 15638257865) (lf 15638257865))) (node (node (lf 81604190059559036492267526) (lf 9297861653864642740240) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16308920467) (lf 9298059825442386935848) (lf 16308920467) (lf 16308920467)) (node (lf 15101206733) (lf 1044920335231418382) (lf 15101206733) (lf 15101206733)) (node (lf 16309182643) (lf 7969822193439333613606) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147925125) (lf 9298059812248247402512) (lf 12147925125) (lf 12147925125)) (node (lf 864792845495992488) (lf 8264952088618760306734) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12691792317210438565960) (lf 1130534360702631992) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227907) (lf 9076843038133824847960) (lf 3227907) (lf 3227907))) (node (node (lf 10551816850382935736334) (lf 7084369465202851627036) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 680003) (lf 7896107283534492270646) (lf 680003) (lf 680003)) (node (lf 12986944728738600517712) (lf 5460866824533992112136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293509))) (node (node (node (lf 11342520453) (lf 11543273516) (lf 11342520453) (lf 11342520453)) (node (lf 15772016811) (lf 7896125284738862252062) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 1130533257969762312) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980484331) (lf 8707836057283482812428) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973581) (lf 6715371526736136437776) (lf 1140973581) (lf 1140973581)) (node (lf 12685058197) (lf 7084333445201925619756) (lf 12685058197) (lf 12685058197)) (node (lf 64327135043605) (lf 1044920335634071572) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513849524) (lf 9076680890955053170744) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10671546515) (lf 6198817663272125448220) (lf 10671546515) (lf 10671546515)) (node (lf 1564827) (lf 7527172397661583638574) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 1130537660042870852) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244301)) (node (node (lf 1581201) (lf 7896107269240841109532) (lf 1581201) (lf 1581201)) (node (lf 117111747289221) (lf 9298059838636526469184) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 8707502788712033533960) (lf 843877) (lf 843877)) (lf 3539287))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 352291) (lf 8265060165114212745244) (lf 352291) (lf 352291)) (node (lf 1026937276696404100) (lf 9298077853035035983936) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892581) (lf 7674512142180183867400) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 11677319203) (lf 1138699) (lf 1138699)) (node (lf 59926403964941) (lf 116558836432926) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301325) (lf 1107970729612066824) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484325) (lf 1153056753933271052) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140957193) (lf 8264898028930557345808) (lf 1140957193) (lf 1140957193)) (node (lf 31339772796951) (lf 8264925065921484406828) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726248130400518164) (lf 1130534358286712852) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805995245751) (lf 1153035866164822072) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14429708439) (lf 7084261378811794538524) (lf 14429708439) (lf 14429708439)) (node (lf 1400987) (lf 7896125293534955274286) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 972891879123910736) (lf 1810587) (lf 1810587)) (lf 3195157))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 7527028273677414498334) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 116561655005256) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 9076680864566774104072) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888517) (lf 1135012667535654947) (lf 24740957888517) (lf 24740957888517)) (node (lf 131404458746023) (lf 6715398561528040243240) (lf 131404458746023) (lf 131404458746023)) (node (lf 14966988943) (lf 1130522263121756172) (lf 14966988943) (lf 14966988943)) (node (lf 1958119) (lf 8560226076996030562318) (lf 1958119) (lf 1958119))) (node (node (lf 1204243) (lf 7527055287578597376016) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 7822284272944942678060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 828753601303609382) (lf 1761367) (lf 1761367)) (node (lf 7047159865) (lf 9002947964452679057476) (lf 7047159865) (lf 7047159865))) (node (node (lf 1220745) (lf 92369446043676) (lf 1220745) (lf 1220745)) (node (lf 16980123837) (lf 7527136372163099492404) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 1071975468972752984) (lf 6241820749) (lf 6241820749)) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981128999046) (lf 7379481342685233922078) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14564270217) (lf 9298167936022699835476) (lf 14564270217) (lf 14564270217)) (node (lf 1908967) (lf 1153055654153191432) (lf 1908967) (lf 1908967))) (node (node (lf 7526974222789667537028) (lf 5829873768000938803216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362444817) (lf 7379517376979811090472) (lf 4362444817) (lf 4362444817)) (node (lf 15101206733) (lf 1130485979371716622) (lf 15101206733) (lf 15101206733)) (node (lf 130857723298000) (lf 9076861015148939018260) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10182981059645083369476) (lf 7822239221555506102288) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11511056563710617616424) (lf 9298113870836938735660) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1777753) (lf 140754334040102) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131228) (lf 9002983999846767853648) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269899) (lf 7822203199355556839452) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 8265105214304626065460) (lf 12819292319) (lf 12819292319)) (node (lf 9298167940976408625308) (lf 1108015261108060268) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3350935))) (node (node (node (lf 9740061023700435124228) (lf 10469531676) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128105521160359) (lf 7527136360068471586846) (lf 128105521160359) (lf 128105521160359)) (node (lf 15772246155) (lf 828747552714588168) (lf 15772246155) (lf 15772246155)) (node (lf 1049465172316979368) (lf 1153022669072302092) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11745239183) (lf 6641539514444890226704) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593337364) (lf 7896161319033439420456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 1130534357884059662) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 8560226090190170095654) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136348821) (lf 9298077826646756917264) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 7527091332868290822190) (lf 516147) (lf 516147)) (node (lf 15101272279) (lf 972885277557686299) (lf 15101272279) (lf 15101272279)) (node (lf 3449251) (lf 1153055659521900632) (lf 3449251) (lf 3449251))) (node (node (lf 12819095695) (lf 9297978754052024352796) (lf 12819095695) (lf 12819095695)) (node (lf 97926681115943860034904130) (lf 112162400469046) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401323098192) (lf 9002641686692668473352) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3457357)))) (node (node (node (node (lf 548871) (lf 3408225) (lf 548871) (lf 548871)) (node (lf 15369347241) (lf 9298113862040845713436) (lf 15369347241) (lf 15369347241)) (node (lf 1646727) (lf 9298113881832055013440) (lf 1646727) (lf 1646727)) (node (lf 1990887) (lf 7969741112153366380552) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 12080144436) (lf 13624254603) (lf 13624254603)) (node (lf 12684992653) (lf 138549069316126) (lf 12684992653) (lf 12684992653)) (node (lf 130305886822541) (lf 698136016963354636) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484269) (lf 7674593210272011567118) (lf 16980484269) (lf 16980484269))) (node (node (lf 10035389073414974177288) (lf 6641602564839673528336) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424633159703) (lf 7822230229749414133804) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237829) (lf 882790749182656534) (lf 121510599237829) (lf 121510599237829)) (node (lf 135805928128694) (lf 9002983986652628320312) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118209782145171) (lf 7895918118056491204636) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 8265096203806836424750) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 1062963871671484496) (lf 1826971) (lf 1826971)) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 92369580261406) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 138551887888456) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941733) (lf 8781587002582412951560) (lf 1941733) (lf 1941733))) (node (node (lf 112709673787531) (lf 954875276826345507) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071952929991475342) (lf 7822203205952626606120) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1826959) (lf 1130533258238197772) (lf 1826959) (lf 1826959)) (node (lf 16040960233) (lf 1153035863346249742) (lf 16040960233) (lf 16040960233))) (node (node (lf 14161207443) (lf 9297942718657935556624) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 105564659515436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 936839992360697894) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1024123) (lf 8707836088069808390212) (lf 1024123) (lf 1024123))) (node (node (lf 14563844233) (lf 7084324429206577840156) (lf 14563844233) (lf 14563844233)) (node (lf 12684992669) (lf 9298023803242437673012) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 140754334449752) (lf 6241755165) (lf 6241755165)) (lf 3326247))) (node (node (node (lf 2617434119) (lf 711647910458277904) (lf 2617434119) (lf 2617434119)) (node (lf 2751782921) (lf 95668115193886) (lf 2751782921) (lf 2751782921)) (node (lf 128107668906181) (lf 138552827412566) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 7969633027961332547596) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980976582788) (lf 6641530507245635469328) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1466419) (lf 7822284270745919422504) (lf 1466419) (lf 1466419)) (node (lf 1712329) (lf 1130504671069667342) (lf 1712329) (lf 1712329)) (node (lf 1990771) (lf 1153035863883120662) (lf 1990771) (lf 1990771))) (node (node (lf 14295408787) (lf 7379562399781945344016) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719529) (lf 117659287601196) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287348809) (lf 1130517868027969592) (lf 53332287348809) (lf 53332287348809)) (node (lf 9335178535360133824700) (lf 9003056057440805912656) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164998020038606860) (lf 95667980976156) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702584) (lf 138550545711156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054815) (lf 1108016360619688046) (lf 6376054815) (lf 6376054815)) (lf 3506497))) (node (node (node (lf 9740205152083120300038) (lf 1008893184392585246) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 15637749897) (lf 105563719991326) (lf 15637749897) (lf 15637749897)) (node (lf 59928820162573) (lf 936833943771676680) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 1153029266142167052) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911367) (lf 7526983229984559317008) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170901) (lf 8265105207707556298792) (lf 12148170901) (lf 12148170901)) (node (lf 14430134419) (lf 140754333843470) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 8781623047872106397734) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47830836371475) (lf 9298113855443775946768) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564861) (lf 100067235512366) (lf 1564861) (lf 1564861)) (node (lf 15101272265) (lf 1044942876092203076) (lf 15101272265) (lf 15101272265)) (node (lf 3178761) (lf 1153055660595642472) (lf 3178761) (lf 3178761))) (node (node (lf 15100797085) (lf 7822284264148849655836) (lf 15100797085) (lf 15100797085)) (node (lf 97926681115943859833552900) (lf 117659958689846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305041) (lf 5534662808028219293704) (lf 15101305041) (lf 15101305041)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 12148121733) (lf 117658213859356) (lf 12148121733) (lf 12148121733)) (node (lf 1761415) (lf 117660629778496) (lf 1761415) (lf 1761415)) (node (lf 7315726437) (lf 7674674271766769500168) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 12214362166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 7084324435803647606824) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 747682759690207244) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 7969822180245194080270) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731956873) (lf 7527046280379342618640) (lf 9731956873) (lf 9731956873)) (node (lf 101717107859607) (lf 7084369473998944649260) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 1130522263792844822) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913369) (lf 9076843020541638803512) (lf 7986913369) (lf 7986913369))) (node (node (lf 1237141) (lf 6420223628153316507676) (lf 1237141) (lf 1237141)) (node (lf 4094074925) (lf 9298167915131978907694) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 1130537660848177232) (lf 2056395) (lf 2056395)) (lf 3473693))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 7084324430306089467934) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399365) (lf 116561923440716) (lf 14027399365) (lf 14027399365)) (node (lf 1892455) (lf 8560262102494514708488) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 13690830915) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154485289) (lf 95668786282536) (lf 3154485289) (lf 3154485289)) (node (lf 53331750395977) (lf 1130537656284774412) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040927441) (lf 9076842997451894620174) (lf 16040927441) (lf 16040927441))) (node (node (lf 46731190509587) (lf 7527082309176361648144) (lf 46731190509587) (lf 46731190509587)) (node (lf 3825655861) (lf 109962706092076) (lf 3825655861) (lf 3825655861)) (node (lf 16577667287) (lf 1130531060959739942) (lf 16577667287) (lf 16577667287)) (node (lf 2072701) (lf 8707908145663846449220) (lf 2072701) (lf 2072701))) (node (node (lf 1777849) (lf 7895981168451274506268) (lf 1777849) (lf 1777849)) (node (lf 4362592311) (lf 109963242962996) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 1130534363923857512) (lf 16980386013) (lf 16980386013)) (lf 3309873))) (node (node (node (lf 10134610055) (lf 864770297789153296) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241161) (lf 8264952079822667284510) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443753096) (lf 698136016694919176) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 6789149493632830849036) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 7526974222785304559632) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308936883) (lf 7527172394363048755240) (lf 16308936883) (lf 16308936883)) (node (lf 1712273) (lf 1130517865209397262) (lf 1712273) (lf 1712273)) (node (lf 16443662515) (lf 1153055655092715542) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312389) (lf 9298023783451228373008) (lf 10537312389) (lf 10537312389)) (node (lf 12953526453) (lf 6715425586424339398702) (lf 12953526453) (lf 12953526453)) (node (lf 6510288981) (lf 1062950677531951160) (lf 6510288981) (lf 6510288981)) (node (lf 3162371) (lf 1153055658985029712) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 7896017197248293535772) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151800) (lf 8265006136212335362102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14967038111) (lf 140753864188020) (lf 14967038111) (lf 14967038111)) (lf 3195205))) (node (node (node (lf 11342520455) (lf 963864884029186092) (lf 11342520455) (lf 11342520455)) (node (lf 11611234443) (lf 9298059819944828796958) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 1044920334828765192) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 9002947933666353479692) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 86871082516496) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416622741) (lf 123156577386536) (lf 12416622741) (lf 12416622741)) (node (lf 64327403610181) (lf 882790749048438804) (lf 64327403610181) (lf 64327403610181)) (node (lf 134705544077493) (lf 7674728341350577111096) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256632915856606773254) (lf 9298167898639304491024) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056381) (lf 8265006131814288850990) (lf 2056381) (lf 2056381)) (node (lf 778323) (lf 1071964473856475204) (lf 778323) (lf 778323)) (node (lf 3293449) (lf 1153056760375722092) (lf 3293449) (lf 3293449))) (node (node (lf 1286289) (lf 105563585773596) (lf 1286289) (lf 1286289)) (node (lf 125908377215173) (lf 7822320312737077985344) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248821465) (lf 7674485120582419595272) (lf 17248821465) (lf 17248821465)) (lf 3539285)))) (node (node (node (node (lf 80273610948740) (lf 3211625) (lf 80273610948740) (lf 80273610948740)) (node (lf 125356406571176) (lf 6420223629252828135454) (lf 125356406571176) (lf 125356406571176)) (node (lf 48933703852101) (lf 7822338331533634011208) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693637) (lf 7674728314962298044424) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143932939) (lf 954868679756505152) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049777679) (lf 8264916056523206393896) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027415695) (lf 882790748511567884) (lf 14027415695) (lf 14027415695)) (node (lf 201218077835310) (lf 9076626824669780443150) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 114908697043081) (lf 94567664025616) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015642742935) (lf 9297978762848117375020) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 1130533258909286422) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986683961) (lf 1153055657374416952) (lf 7986683961) (lf 7986683961))) (node (node (lf 1515671) (lf 7527028272577902870556) (lf 1515671) (lf 1515671)) (node (lf 8389107757) (lf 7527091336166825705524) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 1044953871208480856) (lf 6510321749) (lf 6510321749)) (lf 3408159))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 7895981169550786134046) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564335817) (lf 123158993305676) (lf 14564335817) (lf 14564335817)) (node (lf 7449927719) (lf 9003056017858387312648) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093893) (lf 1135024762163740739) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154452497) (lf 8264952085320225423400) (lf 3154452497) (lf 3154452497)) (node (lf 1513254010118275088) (lf 140747891376140) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 17248919761) (lf 9076626827968315326484) (lf 17248919761) (lf 17248919761))) (node (node (lf 46732801187861) (lf 98965710602256) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542185) (lf 9298077842039919706156) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577716439) (lf 1130534359494672422) (lf 16577716439) (lf 16577716439)) (node (lf 114852565098911132447113276) (lf 9076861041537218084932) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 253979) (lf 6715398554930970476572) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 112162266251316) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 1071986464089030764) (lf 14832803997) (lf 14832803997)) (lf 3277113))) (node (node (node (lf 1237127) (lf 1134986279256350736) (lf 1237127) (lf 1237127)) (node (lf 57728185999369) (lf 7527091324072197799966) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772262603) (lf 698140414741495816) (lf 15772262603) (lf 15772262603)) (node (lf 15638257833) (lf 7969822179145682452492) (lf 15638257833) (lf 15638257833))) (node (node (lf 9961448974183116652550) (lf 85771570872336) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1089971177462849682) (lf 109962437656616) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14027432081) (lf 1130531059349127182) (lf 14027432081) (lf 14027432081)) (node (lf 9224480056519836713138) (lf 8560118003799113007142) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408773) (lf 109960827043856) (lf 14295408773) (lf 14295408773)) (node (lf 516157) (lf 9297969756748374245422) (lf 516157) (lf 516157)) (node (lf 123709622509781) (lf 1130537659237564472) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260675) (lf 1153049062452035672) (lf 3260675) (lf 3260675))) (node (node (lf 10551960965571011592206) (lf 7527091322972686172188) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 9298059833138968330294) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 6789032397843495747592) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342661))) (node (node (node (lf 11342585993) (lf 900815587817930787) (lf 11342585993) (lf 11342585993)) (node (lf 15771984011) (lf 112160789856286) (lf 15771984011) (lf 15771984011)) (node (lf 112713566560397) (lf 1071941932593037320) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726093) (lf 9076770938758344933388) (lf 15906726093) (lf 15906726093))) (node (node (lf 44531361898509) (lf 7084306408210998558736) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443220149) (lf 7379481350381815316524) (lf 16443220149) (lf 16443220149)) (node (lf 102762974726248130400632900) (lf 1130531059751780372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1103514964915290292) (lf 7969930289725995352120) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282159251) (lf 6346391615862070296604) (lf 12282159251) (lf 12282159251)) (node (lf 2056383) (lf 7822320302841473335342) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 1107993270875504708) (lf 1827037) (lf 1827037)) (lf 3162383)) (node (node (lf 1843345) (lf 9298059818845317169180) (lf 1843345) (lf 1843345)) (node (lf 125908377182341) (lf 109964048269376) (lf 125908377182341) (lf 125908377182341)) (node (lf 876645) (lf 8781289765007005958152) (lf 876645) (lf 876645)) (lf 3211609))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 155653) (lf 155653)) (node (lf 417827) (lf 9298077833243826683932) (lf 417827) (lf 417827)) (node (lf 1026937276964839556) (lf 112163071557696) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1925349) (lf 7674521149379438624776) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 11677491246) (lf 1006739467) (lf 1006739467)) (node (lf 7315234829) (lf 9298122870339612098590) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323533) (lf 1130538755527983112) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 6789068429939049660430) (lf 15906676941) (lf 15906676941))) (node (node (lf 44531361882121) (lf 9297915697060171284496) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772698647) (lf 95669054717996) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530437) (lf 747682760361295894) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805189939383) (lf 8560262128882793775160) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12282159239) (lf 7379409283991684235292) (lf 12282159239) (lf 12282159239)) (node (lf 2056363) (lf 9298077843139431333934) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 1130522267685158992) (lf 1827027) (lf 1827027)) (lf 3277077))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 7822176178857304195102) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 9298122893429356281928) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908965) (lf 1153029265873731592) (lf 1908965) (lf 1908965))) (node (node (lf 42334217805837) (lf 12885450816) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 7084333443002902364200) (lf 131403384938639) (lf 131403384938639)) (node (lf 1958091) (lf 1044920335097200652) (lf 1958091) (lf 1958091)) (node (lf 16040911023) (lf 8781587005880947834894) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 7822203192758487072784) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 7896071249239915102252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254295) (lf 1130504672680280102) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338862825560) (lf 9076734940747651481668) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1515669) (lf 6420241642551826022428) (lf 1515669) (lf 1515669)) (node (lf 12685058221) (lf 7822284277342989189172) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1130534362850115672) (lf 8389369941) (lf 8389369941)) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652230) (lf 7527055295275178770462) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638012041) (lf 123159530176596) (lf 15638012041) (lf 15638012041)) (node (lf 15638257831) (lf 1153056753664835592) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046280383705464964) (lf 6198808649475800924176) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362412049) (lf 8264961092519480180776) (lf 4362412049) (lf 4362412049)) (node (lf 1712333) (lf 747682759824424974) (lf 1712333) (lf 1712333)) (node (lf 140753462198480) (lf 1153056754470141972) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10182981059645553156100) (lf 8264961079325340647440) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 106115288719541) (lf 116559775957036) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348821) (lf 882806692436803640) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513900345131196) (lf 9076770976141740277840) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286173) (lf 7895990175650529263644) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 117659824472116) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 1130538762238869612) (lf 1826911) (lf 1826911)) (lf 3375425))) (node (node (node (lf 9740205138888510980100) (lf 864777994370547742) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128104447402121) (lf 7822284265248361283614) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 1130504670667014152) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 7674728317161321299980) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911371) (lf 6715326490739862650896) (lf 96217938911371) (lf 96217938911371)) (node (lf 11363716799950966136852) (lf 8265096200508301541416) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16309199059) (lf 1098963530759962638) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 8781587019075087368230) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230220957683957892) (lf 112159850332176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516123) (lf 7822239238048180518958) (lf 516123) (lf 516123)) (node (lf 14564384969) (lf 972885282054144068) (lf 14564384969) (lf 14564384969)) (node (lf 3514795) (lf 1153056759033544792) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140077751713934) (lf 100066027552796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926090784102505085681668) (lf 8265096208204882935862) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321433) (lf 9076428662987640897544) (lf 15101321433) (lf 15101321433)) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148088965) (lf 116558702215196) (lf 12148088965) (lf 12148088965)) (node (lf 15503909065) (lf 116561118134336) (lf 15503909065) (lf 15503909065)) (node (lf 1990891) (lf 8560036922513145774088) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 864791188308672547) (lf 11476787339) (lf 11476787339)) (node (lf 15906349229) (lf 6420241649148895789096) (lf 15906349229) (lf 15906349229)) (node (lf 8707854109071898132676) (lf 698139315498287116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 8560036925811680657422) (lf 15906480301) (lf 15906480301))) (node (node (lf 79724190736521) (lf 6715389541134645952528) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855654) (lf 8264952087519248678956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771141) (lf 1130511268676403222) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805122822326) (lf 9076770962947600744504) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 100615985488007) (lf 9297870667660967264284) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575917) (lf 116559910174766) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 1071971070926241872) (lf 1728715) (lf 1728715)) (lf 3375389))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 6420241643651337650206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 7896161338824648720460) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547845) (lf 9002947931467330224136) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049483) (lf 963882476215304259) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 7895990182247599030312) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1958031) (lf 1071941932861472780) (lf 1958031) (lf 1958031)) (node (lf 17248936173) (lf 8560262105793049591822) (lf 17248936173) (lf 17248936173))) (node (node (lf 7748434236364146507923) (lf 95667175669776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 7527172396562072010796) (lf 1515577) (lf 1515577)) (node (lf 14564384979) (lf 972868789379727398) (lf 14564384979) (lf 14564384979)) (node (lf 2072827) (lf 9002983993249698086980) (lf 2072827) (lf 2072827))) (node (node (lf 14564139157) (lf 7379472334386467536924) (lf 14564139157) (lf 14564139157)) (node (lf 16980091053) (lf 105565196386356) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 1062977065811017832) (lf 8389369885) (lf 8389369885)) (lf 3178801))) (node (node (node (lf 9597689991) (lf 774698303698001936) (lf 9597689991) (lf 9597689991)) (node (lf 7046766631) (lf 7084360459103108497438) (lf 7046766631) (lf 7046766631)) (node (lf 119310502109321) (lf 138553498501216) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023655) (lf 1152999579327774732) (lf 2023655) (lf 2023655))) (node (node (lf 1171471) (lf 6715317483540607893520) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 8265006128515753967656) (lf 3691421747) (lf 3691421747)) (node (lf 14027399313) (lf 882790748645785614) (lf 14027399313) (lf 14027399313)) (node (lf 7986913395) (lf 9076770944255903072278) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626131) (lf 7527136352371890192400) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526455) (lf 9298167914032467279916) (lf 12953526455) (lf 12953526455)) (node (lf 6510288983) (lf 1130522266074546232) (lf 6510288983) (lf 6510288983)) (node (lf 17249050849) (lf 9076843033735778336848) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663780156267462668) (lf 7084360458003596869660) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575609) (lf 7379562420672666271798) (lf 12953575609) (lf 12953575609)) (node (lf 15101321431) (lf 1130538762373087342) (lf 15101321431) (lf 15101321431)) (lf 3522881))) (node (node (node (lf 9740205152083120300036) (lf 10603749406) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 128105521160329) (lf 7527172388865490616350) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 1130517864806744072) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 7969930265536739541004) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671480967) (lf 7822131135164449013776) (lf 10671480967) (lf 10671480967)) (node (lf 16443154611) (lf 9298122875837170237480) (lf 16443154611) (lf 16443154611)) (node (lf 16309182611) (lf 747682760227078164) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461525) (lf 1153040263003439142) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47832446984211) (lf 116557896908816) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548467) (lf 7527136368864564609070) (lf 1548467) (lf 1548467)) (node (lf 1008925627905638600) (lf 1130531062973005892) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3211529) (lf 1153056760107286632) (lf 3211529) (lf 3211529))) (node (node (lf 1302673) (lf 7896071240443822080028) (lf 1302673) (lf 1302673)) (node (lf 117111747322053) (lf 123157516910646) (lf 117111747322053) (lf 117111747322053)) (node (lf 17248821469) (lf 6124958618387998687240) (lf 17248821469) (lf 17248821469)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 15369412781) (lf 123155772080156) (lf 15369412781) (lf 15369412781)) (node (lf 1892487) (lf 9298167925027583557696) (lf 1892487) (lf 1892487)) (node (lf 7852597349) (lf 7969822176946659196936) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 900825483422752832) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 7379472340983537303592) (lf 3154436111) (lf 3154436111)) (node (lf 8707854107422429315212) (lf 1130494775330652172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 8560117990604973473806) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114908697059465) (lf 7822194185559232315408) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669479) (lf 7379517379178834346028) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 1044920335768289302) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913337) (lf 1153049060304551992) (lf 7986913337) (lf 7986913337))) (node (node (lf 10134659209) (lf 6715371533333206204444) (lf 10134659209) (lf 10134659209)) (node (lf 4094074909) (lf 123156980039726) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 1107999867945271376) (lf 1663131) (lf 1663131)) (lf 3490077))) (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 100616656707719) (lf 7379472335485979164702) (lf 100616656707719) (lf 100616656707719)) (node (lf 14564270277) (lf 9298122895628379537484) (lf 14564270277) (lf 14564270277)) (node (lf 7449944167) (lf 8707836055084459556872) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787525) (lf 963886874261880899) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362461229) (lf 7084360464600666636328) (lf 4362461229) (lf 4362461229)) (node (lf 44535388905489) (lf 1107970729880502284) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248936145) (lf 9076861011850404134926) (lf 17248936145) (lf 17248936145))) (node (node (lf 46732801122323) (lf 7822230214356251344912) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737953558569) (lf 7822338316140471222316) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564384919) (lf 1062940781927301158) (lf 14564384919) (lf 14564384919)) (node (lf 14020088513050675347548) (lf 9003056050843736145988) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14564139145) (lf 9297933718055750565916) (lf 14564139145) (lf 14564139145)) (node (lf 4362592303) (lf 7822338320538517733428) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 1130537662458789992) (lf 15101304989) (lf 15101304989)) (lf 3391797))) (node (node (node (lf 11208351879) (lf 954842291477438480) (lf 11208351879) (lf 11208351879)) (node (lf 3825541129) (lf 9297969747952281223198) (lf 3825541129) (lf 3825541129)) (node (lf 1663051) (lf 1130481580922486792) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 7674593209172499939340) (lf 7047028777) (lf 7047028777))) (node (node (lf 25840603750411) (lf 7822122127965194256400) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282388627) (lf 7822320299542938452008) (lf 12282388627) (lf 12282388627)) (node (lf 14027432137) (lf 972862741193359374) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 1153056754604359702) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147990677) (lf 105562780467216) (lf 12147990677) (lf 12147990677)) (node (lf 12416622761) (lf 7527082325669036064814) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 1130533261190987832) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 1153056758496673872) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 9297969746852769595420) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 9298023804341949300790) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 140753998405750) (lf 1826975) (lf 1826975)) (lf 3227973))) (node (node (node (lf 9731907717) (lf 1135001672419213347) (lf 9731907717) (lf 9731907717)) (node (lf 15772000427) (lf 109961766567966) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 1130531058946473992) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 9076734909961325903884) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187857) (lf 6346436645261274316816) (lf 1187857) (lf 1187857)) (node (lf 16443187381) (lf 138549740404776) (lf 16443187381) (lf 16443187381)) (node (lf 48933972254741) (lf 1130511268542185492) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980628) (lf 7969876246530466807864) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10256777031044682629126) (lf 123154966773776) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564851) (lf 9298023799943902789678) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 1130534361507938372) (lf 778315) (lf 778315)) (node (lf 3326217) (lf 1153056760912593012) (lf 3326217) (lf 3326217))) (node (node (lf 1581213) (lf 7527172387765978988572) (lf 1581213) (lf 1581213)) (node (lf 117111478853765) (lf 7896107289032050409536) (lf 117111478853765) (lf 117111478853765)) (node (lf 17248821457) (lf 7969633025762309292040) (lf 17248821457) (lf 17248821457)) (lf 3359063)))) (node (node (node (node (lf 1089541) (lf 3228009) (lf 1089541) (lf 1089541)) (node (lf 125355869667460) (lf 6641584558137745408030) (lf 125355869667460) (lf 125355869667460)) (node (lf 57729796874309) (lf 9298077857433082495048) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 7969876220142187741192) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 963875879145439267) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 9297933724652820332584) (lf 96218744414351) (lf 96218744414351)) (node (lf 1827025) (lf 936833944040112140) (lf 1827025) (lf 1827025)) (node (lf 201218077802542) (lf 1153022669206519822) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 14026940557) (lf 6715398548333900709904) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322663) (lf 100067101294636) (lf 135802505322663) (lf 135802505322663)) (node (lf 9002984002601856041108) (lf 1130534358420930582) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852597337) (lf 1153056756886061112) (lf 7852597337) (lf 7852597337))) (node (node (lf 1777815) (lf 7822176177757792567324) (lf 1777815) (lf 1777815)) (node (lf 8389107741) (lf 8264961099116549947444) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 1130531064315183192) (lf 6510321741) (lf 6510321741)) (lf 3440927))) (node (node (node (lf 1613957) (lf 3391869) (lf 1613957) (lf 1613957)) (node (lf 819750800968704134) (lf 9297933719155262193694) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15638077641) (lf 138552156323916) (lf 15638077641) (lf 15638077641)) (node (lf 7986798631) (lf 9076842994153359736840) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835717) (lf 14362001475) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362461201) (lf 9297969753449839362088) (lf 4362461201) (lf 4362461201)) (node (lf 1513262256791027728) (lf 140746884603916) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17248886993) (lf 7969930269934786052116) (lf 17248886993) (lf 17248886993))) (node (node (lf 10182836931262867980292) (lf 7084369458605781860368) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362543157) (lf 112161729380396) (lf 4362543157) (lf 4362543157)) (node (lf 14967038103) (lf 1130537658029604902) (lf 14967038103) (lf 14967038103)) (node (lf 141304224719085) (lf 1153056757691367492) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286299) (lf 7084333436405832597532) (lf 1286299) (lf 1286299)) (node (lf 12953575607) (lf 7896161325630509187124) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 1130534364192292972) (lf 16980353229) (lf 16980353229)) (lf 3359035))) (node (node (node (lf 1368199) (lf 9663963152) (lf 1368199) (lf 1368199)) (node (lf 12416524455) (lf 8264961087021922041886) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 1130485978969063432) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 8560117989505461846028) (lf 15638241481) (lf 15638241481))) (node (node (lf 96216999387275) (lf 6198817656675055681552) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 7896125290236420390952) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 1062934733740933134) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 9076626837863919976486) (lf 2007157) (lf 2007157))) (node (node (lf 14295670933) (lf 7822338300747308433424) (lf 14295670933) (lf 14295670933)) (node (lf 499763) (lf 98967723868206) (lf 499763) (lf 499763)) (node (lf 119311441764553) (lf 1130538758749208632) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293443) (lf 9003074076237361938520) (lf 3293443) (lf 3293443))) (node (node (lf 10551960982613777399830) (lf 7822239228152575868956) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 109963377180726) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 7674476113383164837896) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457353))) (node (node (node (lf 13490069641) (lf 918829986595848227) (lf 13490069641) (lf 13490069641)) (node (lf 1053937981860438154) (lf 7896161313535881281566) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 121510062301381) (lf 1130534357481406472) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726061) (lf 1153040261258608652) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140973577) (lf 7379454313390888255504) (lf 1140973577) (lf 1140973577)) (node (lf 16443154581) (lf 7527055302971760164908) (lf 16443154581) (lf 16443154581)) (node (lf 102762089264516544363790356) (lf 1062934734143586324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041811574325428) (lf 8560226100085774745656) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14429642899) (lf 6420178592157042720796) (lf 14429642899) (lf 14429642899)) (node (lf 1466539) (lf 7896107279136445759534) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 1130538759554515012) (lf 1810643) (lf 1810643)) (lf 3244303)) (node (node (lf 1843393) (lf 109961632350236) (lf 1843393) (lf 1843393)) (node (lf 1026937276964864197) (lf 7822338327135587500096) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 876647) (lf 9002650693891923230728) (lf 876647) (lf 876647)) (lf 3359067))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 12148121769) (lf 112160655638556) (lf 12148121769) (lf 12148121769)) (node (lf 1761481) (lf 7896161332227578953792) (lf 1761481) (lf 1761481)) (node (lf 1990885) (lf 6789149491433807593480) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 963869282075697204) (lf 9597722763) (lf 9597722763)) (node (lf 11611234445) (lf 117658348077086) (lf 11611234445) (lf 11611234445)) (node (lf 130306960629957) (lf 140747891343368) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676909) (lf 6789077437138304417806) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 92368640737296) (lf 5435957261) (lf 5435957261)) (node (lf 65424767508519) (lf 7084360466799689891884) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 1130494776001740822) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805928259798) (lf 8707836081472738623544) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14429642887) (lf 7526983236581629083676) (lf 14429642887) (lf 14429642887)) (node (lf 2056347) (lf 112161863598126) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 1044949473161969744) (lf 1827019) (lf 1827019)) (lf 3162391))) (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 7895963155152276619294) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57730333810761) (lf 117661166649416) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443613413) (lf 7969930263337716285448) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000834017446539126980612) (lf 963880277192015939) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855780147877691534) (lf 7379481348182792060968) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663119) (lf 1130531059214909452) (lf 1663119) (lf 1663119)) (node (lf 1958063) (lf 9002947934765865107470) (lf 1958063) (lf 1958063))) (node (node (lf 12013707411) (lf 7895990169053459496976) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 8265006130714777223212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856315822162) (lf 882796796832153638) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1693418338862694456) (lf 1153035866970128452) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1777813) (lf 6641602571436743295004) (lf 1777813) (lf 1777813)) (node (lf 12685058205) (lf 7896071253637961613364) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 1130537661385048152) (lf 6241820701) (lf 6241820701)) (lf 3260711))) (node (node (node (lf 1543626759) (lf 3539325) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 7895990176750040891422) (lf 1384489) (lf 1384489)) (node (lf 119311039013061) (lf 138552693194836) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 6789041407241773760524) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980976582794) (lf 6346382602065745772560) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1369119578441187344) (lf 9297978760649094119464) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 14027432081) (lf 1130494775464869902) (lf 14027432081) (lf 14027432081)) (node (lf 140753462165712) (lf 7969930271034297679894) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 10537312403) (lf 9297978747454954586128) (lf 10537312403) (lf 10537312403)) (node (lf 101717107974313) (lf 8265105209906579554348) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106603593) (lf 1130511270958104632) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445872513900345000124) (lf 1153040265822011472) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10478164980977407000588) (lf 8264925057125391384604) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864796144030826654) (lf 9298167918430513791028) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338135) (lf 1099009161364930670) (lf 6510338135) (lf 6510338135)) (lf 3408193))) (node (node (node (lf 79791760605864921497911300) (lf 954849988058832926) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416524425) (lf 7896071241543333707806) (lf 12416524425) (lf 12416524425)) (node (lf 59928820162629) (lf 882790748243132424) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 7969876222341210996748) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480971) (lf 7084261372214724771856) (lf 10671480971) (lf 10671480971)) (node (lf 12416622771) (lf 9298113868637915480104) (lf 12416622771) (lf 12416622771)) (node (lf 14295916691) (lf 1130537656418992142) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 1153035864956862502) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 7896161305839299887120) (lf 1237015) (lf 1237015)) (node (lf 1007679) (lf 7896026214343152943150) (lf 1007679) (lf 1007679)) (node (lf 15101272277) (lf 972885279906660420) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 9076861061328427384936) (lf 3547567) (lf 3547567))) (node (node (lf 1302685) (lf 7379562406379015110684) (lf 1302685) (lf 1302685)) (node (lf 97926681079912863791333380) (lf 9298113876334496874550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821471) (lf 1152998479547695112) (lf 17248821471) (lf 17248821471)) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 15369412777) (lf 8265105201110486532124) (lf 15369412777) (lf 15369412777)) (node (lf 14430052487) (lf 8265105220901695832128) (lf 14430052487) (lf 14430052487)) (node (lf 133056612319460) (lf 1153012773199069192) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 13624270987) (lf 963870381587324982) (lf 13624270987) (lf 13624270987)) (node (lf 15906218125) (lf 6641602578033813061672) (lf 15906218125) (lf 15906218125)) (node (lf 8117504253868195217548) (lf 1130484879725854732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 7231952417295469838350) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956877) (lf 7084324422609508073488) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 9297969755648862617644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 936833944711200790) (lf 119311307415701) (lf 119311307415701)) (node (lf 1112522164304265398) (lf 1153040264211398712) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782210711) (lf 86871887822876) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 8265105211006091182126) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 1130534362313244752) (lf 2056403) (lf 2056403)) (lf 3391773))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 6641602572536254922782) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101460473106039078920) (lf 8265096220299510841420) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2007269) (lf 9076734907762302648328) (lf 2007269) (lf 2007269))) (node (node (lf 112710479093899) (lf 1008918473160097859) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 8264925063722461151272) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071978771065159822) (lf 1130534357749841932) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040960209) (lf 9076770939857856561166) (lf 16040960209) (lf 16040960209))) (node (node (lf 1220629) (lf 7084360451406527102992) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 7822320301741961707564) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415315) (lf 1130522264866586662) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056435) (lf 9076770969544670511172) (lf 2056435) (lf 2056435))) (node (node (lf 1515657) (lf 7527046286976412385308) (lf 1515657) (lf 1515657)) (node (lf 16980091037) (lf 7527172400960118521908) (lf 16980091037) (lf 16980091037)) (node (lf 15101305045) (lf 1130533264412213352) (lf 15101305045) (lf 15101305045)) (lf 3211569))) (node (node (node (lf 11208302727) (lf 819734300642795536) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174537) (lf 7379508364282998194206) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668971721) (lf 698134917183275016) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 1153002877862707212) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204107) (lf 7084252365015470014480) (lf 17043571204107) (lf 17043571204107)) (node (lf 12282405043) (lf 9298023796645367906344) (lf 12282405043) (lf 12282405043)) (node (lf 1843409) (lf 1130511268139532302) (lf 1843409) (lf 1843409)) (node (lf 16577896691) (lf 1153040261929697302) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670547) (lf 7822284257551779889168) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639145) (lf 123156845821996) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 1044936279022436408) (lf 5973401673) (lf 5973401673)) (node (lf 17249050817) (lf 1153049061915164752) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537312397) (lf 7379508363183486566428) (lf 10537312397) (lf 10537312397)) (node (lf 17248559295) (lf 7527136373262611120182) (lf 17248559295) (lf 17248559295)) (node (lf 1843423) (lf 140753461534830) (lf 1843423) (lf 1843423)) (lf 3547567))) (node (node (node (lf 9731907719) (lf 11274616867) (lf 9731907719) (lf 9731907719)) (node (lf 1044936279962468488) (lf 7822320294045380313118) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344237589254090412032012) (lf 972862740790706184) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 8560226075896518934540) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222791) (lf 8264852992934283558928) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573461) (lf 117659019165736) (lf 134702322573461) (lf 134702322573461)) (node (lf 1089988771796639890) (lf 1130494775867523092) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104664461493) (lf 1153049059096592422) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447049751) (lf 9298122862643030704144) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 7822284274044454305838) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 1062957274601717828) (lf 778333) (lf 778333)) (node (lf 3227913) (lf 9076870070726705397868) (lf 3227913) (lf 3227913))) (node (node (lf 1581215) (lf 8265006121918684200988) (lf 1581215) (lf 1581215)) (node (lf 125907840344261) (lf 138550679928886) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345441489) (lf 6789041405042750504968) (lf 141302345441489) (lf 141302345441489)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (node (lf 15369412741) (lf 138548935098396) (lf 15369412741) (lf 15369412741)) (node (lf 126458200129670) (lf 123158187999296) (lf 126458200129670) (lf 126458200129670)) (node (lf 7047258181) (lf 8560117987306438590472) (lf 7047258181) (lf 7047258181))) (node (node (lf 15944059559947) (lf 918839882200645667) (lf 15944059559947) (lf 15944059559947)) (node (lf 7449468967) (lf 7527046293573482151976) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898083468) (lf 828747552983023628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 8707691943194918322190) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 8264916043329066860560) (lf 14026940559) (lf 14026940559)) (node (lf 100617327796375) (lf 7527091331768779194412) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406084) (lf 1130531059885998102) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986815065) (lf 9076861034940148318264) (lf 7986815065) (lf 7986815065))) (node (node (lf 12416376981) (lf 7084306414808068325404) (lf 12416376981) (lf 12416376981)) (node (lf 8389107765) (lf 138550143057966) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 1130538760359821392) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522845))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 7527046288075924013086) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012101) (lf 117661435084876) (lf 15638012101) (lf 15638012101)) (node (lf 7986815079) (lf 9002983960264349253640) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552868493) (lf 14227767363) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154485265) (lf 7379508369780556333096) (lf 3154485265) (lf 3154485265)) (node (lf 53331750395921) (lf 1130538755796418572) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248919785) (lf 1153055654555844622) (lf 17248919785) (lf 17248919785))) (node (node (lf 29139004465157) (lf 8264952072126085890064) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543159) (lf 7896125292435443646508) (lf 4362543159) (lf 4362543159)) (node (lf 16577650899) (lf 1130533259983028262) (lf 16577650899) (lf 16577650899)) (node (lf 14020088513050675216444) (lf 9076843027138708570180) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 972878684649324680) (lf 94568469331996) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362592287) (lf 7896125296833490157620) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 1130538761970434152) (lf 14832804045) (lf 14832804045)) (lf 3424565))) (node (node (node (lf 1171591) (lf 963849490866397200) (lf 1171591) (lf 1171591)) (node (lf 7046897705) (lf 98966650126366) (lf 7046897705) (lf 7046897705)) (node (lf 5167996939) (lf 698139315229851656) (lf 5167996939) (lf 5167996939)) (node (lf 13282128667113555558440) (lf 7231952416195958210572) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 25840603750407) (lf 8264843985735028801552) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308953267) (lf 7896107275837910876200) (lf 16308953267) (lf 16308953267)) (node (lf 114912724066449) (lf 1130522263255973902) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880243) (lf 7674674288259443916838) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295474325) (lf 7822320286348798918672) (lf 14295474325) (lf 14295474325)) (node (lf 12953526441) (lf 7896017207143898185774) (lf 12953526441) (lf 12953526441)) (node (lf 6510288969) (lf 1071957876786708536) (lf 6510288969) (lf 6510288969)) (node (lf 3219847) (lf 9003056061838852423768) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 98966515908636) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 105565330604086) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 5239505895649074839560) (lf 1843297) (lf 1843297)) (lf 3260741))) (node (node (node (lf 92918464454789) (lf 11543085091) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745452171) (lf 7822338308443889827870) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 1062934733338279944) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429720636300764741676) (lf 1153035863212032012) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9346855575561) (lf 6420223621556246741008) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025301) (lf 6715398563727063498796) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 936833944576983060) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980596) (lf 9002893914660080746552) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10256777044238822162438) (lf 138548129792016) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564843) (lf 105564793733166) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 1098986071620747332) (lf 680011) (lf 680011)) (lf 3195149)) (node (node (lf 1843357) (lf 7822320292945868685340) (lf 1843357) (lf 1843357)) (node (lf 125908377247941) (lf 8265042170506912530496) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005191888) (lf 8559928836122088685576) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3424599)))) (node (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 125356406538372) (lf 6715371534432717832222) (lf 125356406538372) (lf 125356406538372)) (node (lf 44535120437257) (lf 112163608428616) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 8560172030501967134728) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143965709) (lf 963875879145463872) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971431) (lf 94569274638376) (lf 131403384971431) (lf 131403384971431)) (node (lf 1958097) (lf 1130517865075179532) (lf 1958097) (lf 1958097)) (node (lf 1958123) (lf 7674728318260832927758) (lf 1958123) (lf 1958123))) (node (node (lf 14026940553) (lf 7084333429808762830864) (lf 14026940553) (lf 14026940553)) (node (lf 135801968320663) (lf 7379562415175108132908) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 1130537656955863062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852597305) (lf 7969930296323065118788) (lf 7852597305) (lf 7852597305))) (node (node (lf 14563860617) (lf 8264898035527627112476) (lf 14563860617) (lf 14563860617)) (node (lf 12953559221) (lf 100067638165556) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 1062968269717995608) (lf 8389402717) (lf 8389402717)) (lf 3522847))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 1035927981531660455) (lf 94568603549726) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027399305) (lf 9298122900026426048596) (lf 14027399305) (lf 14027399305)) (node (lf 16040927463) (lf 1153049057083326472) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552966797) (lf 15033172035) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362444841) (lf 98967321215016) (lf 4362444841) (lf 4362444841)) (node (lf 12396644407632368042000) (lf 1130484879860072462) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1153052362330144976) (lf 8560226080294565445652) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10182981046450943836164) (lf 7379517363785671557136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3825639465) (lf 7896161321232462676012) (lf 3825639465) (lf 3825639465)) (node (lf 16577650839) (lf 1130538757541249062) (lf 16577650839) (lf 16577650839)) (node (lf 141304224719069) (lf 8560262142076933308496) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1302683) (lf 7379481341585722294300) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 8265096207105371308084) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 1099008061853302892) (lf 14832738461) (lf 14832738461)) (lf 3391803))) (node (node (node (lf 1122313) (lf 9664225296) (lf 1122313) (lf 1122313)) (node (lf 11342766217) (lf 100066161770526) (lf 11342766217) (lf 11342766217)) (node (lf 1925323) (lf 747682759421771784) (lf 1925323) (lf 1925323)) (node (lf 15638241449) (lf 8781478918390379118604) (lf 15638241449) (lf 15638241449))) (node (node (lf 9731956875) (lf 6346391609265000529936) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864341) (lf 9298077839840896450600) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027399313) (lf 1130533258372415502) (lf 14027399313) (lf 14027399313)) (node (lf 8389566549) (lf 1153022670817132582) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516339626117) (lf 7896125277042280857616) (lf 99516339626117) (lf 99516339626117)) (node (lf 499739) (lf 7084369475098456277038) (lf 499739) (lf 499739)) (node (lf 14564384981) (lf 936856485035114564) (lf 14564384981) (lf 14564384981)) (node (lf 3326211) (lf 9076861052532334362712) (lf 3326211) (lf 3326211))) (node (node (lf 10551960982613777399822) (lf 7896026204447548293148) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 42336097181701) (lf 7896125297933001785398) (lf 42336097181701) (lf 42336097181701)) (node (lf 1585320401457348688) (lf 7969624018563054534664) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391821))) (node (node (node (lf 13490266249) (lf 954858784151855150) (lf 13490266249) (lf 13490266249)) (node (lf 1417261) (lf 8265096195010743402526) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1098963530357309448) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 9076842996352382992396) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361898505) (lf 7527028265980833103888) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424759956) (lf 7822203208151649861676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 1130533258775068692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 9002947957855609290808) (lf 2023543) (lf 2023543))) (node (node (lf 10671546503) (lf 6641539521041959993372) (lf 10671546503) (lf 10671546503)) (node (lf 1466523) (lf 109962840309806) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 140750642962500) (lf 1810635) (lf 1810635)) (lf 3457297)) (node (node (lf 1008911880251736208) (lf 7822338307344378200092) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 954875284611965060) (lf 7896125303430559924288) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 843843) (lf 9076437670186895654920) (lf 843843) (lf 843843)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p37945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20dc86ac76b00c5434e2448400a1a312ac2cb50cf80b614fc20b50cd81fa018a838c04b20e1432e2db851aa19314cc38350c78a2606da862c6650d31208e41c8822a18711642cb50c181b61dee41b877a8cef0a1430d846d0ced426e3d682c685930804164482d8d321eac3e1882c8f7b188c3de482b850a11b405347bd8a1e426a3c5c8490f7a0da23b8c78b10561dc285fc20101fa0a54035903d044942f609290bb89ea00a40a150998402092c84c493f8b9e17da290c07b127d147628e857d0a4142e630782790d420ab2164c22905921eb63d687a08f0f20dc3c350b7860a08aa858c037216142d622c84ae80db08040365075808a18f483a46778cca19da04bc097027942ce0928176a0ef190c2209076a163122c20050af891211ec2cb50ad8a6e165a855c5d10b2d402e3208441201542a60e7803301850c6618c831d07113d8632184370c46198a036c63d1ec101ae035800100d9429e18a8242a14b1b3c39e86f4a1471e3c3cd503784f20e223e9d0370fa542860119090a13f1b3c383509d840218f4185822aa13700ec84d500d8c8a403284dc44b080540fe1008305207e01aa84cc2950451425e007862d0a1a100a84ac2970451424e30686f4a1230f5430e84f307d140b621c902ca11f157c846c4e30a81422e367862d0c1d422627a83e8889b18b4286844ca10f010c0bb800500d142160118068a10700cc0e7904ca0e70c2c8395081900e1dca83fc64d0653014420b4327864e0dd4194507d80560434829507b8c42198a839c20120e541e63d2877d90621df283bc535082d41d6100824f045240f403450738c72012c115507184020494182822b02ee1e9c837c82b0f15209602e8824a0db060c2e98540a0d7055c2dd851a8dfb00d410c46f98dfa181c37c50698dc21b8c60550678c620882832c5090b2d418e04380c0a0c31b3c37b505f8d9e18b437b505d87860f14122505b8c6208840a68163003602bc202505987820c8277fceff20b6416479f505b9dfe3bf282cc7211e9520863e188209dff3bfc7a1871f1df53bfe391871d1dfd415e0b182fea0ab021c0795053810e0312386c72d0ea11c2e385860b0e1941463278244a09f0efc7e848358b5e16c420247c186d21f3c3e047b9906a1ee2826c0870185412e0e181bd0185412627286daa08f09cc00d4f61860e08aa78ccf190e3e1c747864f199e321c8c7b05045859e0e22821c7150e263c12820c64b0c1d40fe115903d8f9a1daa81dc04d2041379608381091bc940e681c89390dbe24d281cc6e10dc625aa81bc8390ed91ec641887b0a06b195c11490338f9a20623d6c8370f5940c613882a6a05f13ec42087ef906a1fba226c44d205b00c4201483d8c1e1cbc36a85968e6b16b439a8761907a1d84815c80b0bb91cd62d68734a0530e3c1e5483390821c9c3b1c7631065409e2cf873487cf0f541f347358e561cd2811c72f204540961ea8617083a0f9a811c6d10b2d4086138808d01e5407e37887468197060c2e981e4818f031c00880caa03b16dc1f6848ea0371bb4373860ea0330e6c33a87388fef204440987ca8a5714ac3fb879ca02f06e42ee84f703911d262de8748a02b00bc31782f504ce087a809c03b07fd1d5e3b68755801a1d5c3aa5011811611dc062500f8c460ff2806c31304c6090a805c533082d402628385110b2d401e0e290058bae07fa801c08d053a03ca800c2d707113ffe2db84929ffb10f47fdc643082d3fe616783229d673acc77d8efd0e2e3c02759ceb31e7e1c6c7a64eb38e461c647a24ead87520eb41104e959d2a3acc75787231d353a5674a8ead0e323a4a74ac71b0e2e3a523ddc82b0f753fde01e801a9feb0bb417d83889fe718a424383fc9fe318a424384049fdf16dc2cb478390721e0a414c83710513fb61cf81fe9fd7126424e8fe98a72165a7f3cce319c2165a7f2c631007a10023ecc8070fb13ef629a843b082d049e09383888127070c04947999f7a1e627f1c6490ca20aa27f0c5b108b2130c2474fdf8412006a7ecc4a11fb13f7600c81909fab3f543cc4fdb8d760f4a3b4c7990ed220242ef4fd9893e0ab27ebc0f105593f5642488089fa7052c0ad801a9fa309c41564fcf8b6e14627e6cfbf0bbd3f2e32882448ef31f5441887788f0b20ac3c24fc98b660ea47e3c72d0e913f1641c87d2904b1944121400b8016000430d867707ce209441887d49f8720243fac8490fe93f063c7880a9f7f3e044054fbd909220ea3fbc7630fed3ed67da8a6b1f7707d44c74fb583de3ed27dcc5bd09291ede1d08fa08f231edc41a87909f6f07bc6024fb583ce27ca7d9c7d31072206a7d8c6e1072e1cda7d7c7b7106a21027d6c27105513eae30187089f531d944224fa7812a19cc7d04f9d872a3e727d2c32b1f470df41584fa184e20a427cfc72d075a1a4c3a54f878e563e1a7cec72b0b5a1b8439b4f9b9f120f2a7ccc7c70f1f20fc3c747b5907e1ed27cbc54909c213fa7cac4e10a553e4e09786dd0a353e461678f8c9f1f0e441c789fa9f1b09c41d283889f1706e42d681c89f133e043e34f878b5a1cda7c2c62d08051f3641b87a08ecf1d9c3e64f8389c6146a7c0c83f10793dfe3e28f7d90921e623cac09505211d963b287949ef706e42d0838f03913de60dd85c9076e07722f1c45b091917862f1856f0bc13dde33883830b2d) (ReplayFast.packedGroup 6 0x14442db917782ba3e0a3aec419032a3d7c21084270eb944ae0be812ca16f09ac7b38f5f04ce45e23d3c24d052a2a9a3aecf3b1ea2131c7f245218c4a0872136c4e3215509962db9102835313d41f4419583323b442908e810056065475a804700a245ec7b3844522563fec0408ef10a46091c13682951e2e0c1411287a720de42cc8be41958a423a04015804d035202041328ef10832013421c8445087e3cec7b38f51049a0652132c04d0a423a0401581a9010e1944412801b04820f0416a81af064906a603f8f5f0a423a048bb804d0056091c0438ed10e463d9c1328ef100960c140d487a720de3fec29181770246006a0d4c225052e06a2290ced11ebe1d7475a9191232e4664133825f04d63c5c77883271ece148421390b6a333041c85b5197809a46560178080a3231d7475a804d012a01fc8c88439088a10fc79d8f671ea2124423488ff0d86093480b8ef0a3271c747b85191820e10fc7a8475d8eba463e7af91770e4611147b3518d8c8a18948c5c2430482087c7c8821ca31318c410f475da2fa06bc0128ed1024a03e40428047005e1d748c3c05101011d7678b8ed1048e097c1358ef1064e3d9c18286390eb94616318821ca30700bc10c518180520f540928fb1217945fe3de8f3aa2fb068c76150b789423d420d4c4ad1edd065631c917f22fa04340409079103620647e287cd08863d7c3e78ec30352065478b90b71da145fe015917da20e3a028bdcf5f035e45e63918f16a06718e48195177835e3c5a8bac419086a41e479d51738c72094c1144497883210ac7fd8f66892312442bf849687cb00a41f251718ca2038c120516f8d1a1b0a8b6c2a522d7192c1225017854a405a883d107207d45a61e18324a2cf13b436b812c82e704940b9514f8cd6453a8b2c3bd07a5458e2ee91578eb6202a2fdc5fb22ad45863278240a2bf09e4307515d855a0df413b801b025a456e2c2858d095d456682e9152a2af0a6434c51558a2a10128a9c5d503c94546337914f811209f28a6d03f08d2446a3bcc61b010a009c14280a70ef20f9a8a5c639049a40628a4c64d213d451e2339024a237446c25d43e589ea0f928a2c4590919450e2448404a16f012c85b51418ffa1e3289fc5af0a3140ce81990988c8f1b3c323513d82a204b281fc027207d44ee30e83e8a273143c20151378c2e20c289ac5d507860792899c29504511d663ac80daa263188c2005019852a4062897c6410cc544b625784590116030a871c4f521c544ae132804f010144a6320909ea24f0b54096512589f2306a891c5f907cd1d663be8758a243146488fc58d091d447622c848ea2371f9c3ea4521860a09442908ac2a23318a488151178a2a3e1288ac0511ff53e9622e809290a30f047d2475d84022144115875d0f51442e23483e6a20f3ecc83c5033a06641e2871d0790c2e00a440d8fc507d142fe23084aea133012414a8639045141e630b8656a087192420b503f88d2409281ac6290801407e230801aa033036c83c8228a02f192c1204fb18f0a00327bbc651082d212606a8754907f168480b45118872144241cc24b217d20de127903e906318e481a482f8c26441a40bc7311eed204e02090e29023011484c48078e22410a402c72b2031200e396901e839306e40e441d9837607620efc1bb03bd1cee395873a839706e40e541cd837207320e3c1b9038d0f8e1ea83e287cb0f541f243eb87aa0faa0eec1bb03b9076e0dd81da845b0804116422584020892114c2010451089e100822690031cac7d847378e561cda39cc72b0e711f3e210910a8f3f1f3c3cf47978f9e1e5a3dfc8130f7d1fc640988108f87204c3f8475f8f861d7a3bac7c30ee91d76403875c8fc720bc3f147dd905e1f723bfc82f0efd1d6e41f875a86d320fc1b447df907e1f7a3fec8490ff91f9e41887e68eef20e43bb4753906e1d4a300c8170c0115e640285788fff20042bc47fd8ffa15e23dfc8030af11d6e3ff857886d31efc1b4400d8eb600323acc75900191d4e3a9800c8ebb1d74006475f8ebe0032824c72f2091032e0df80ca8e931cb43a44fbd80b63ef2801c055200504b60e0812c8db71cbc36d41d5837a0752338c7310ce11d1e39687468e8b1cb43a247438e5a1d0a0f2c1bf03c91d2e396874a9f0f0e747c350cf8c9a433a806c05920193f2e02e8fca9f3f16f47cf511389021002888c37d06ee0c8a887c1790035430e2bf84ae8a2300c4316902d0802144428390c2a21b1a9c361508988424222885c029211140d61269034a213110c299907ea16318a48584f9187823e423d5c7c30f55441e12b8656a16f094485b510588ba124a881c4590925191e3238706a06b080414b9034a20340cc32b50ff89f643f640587ed907e1fb2844c3d50c2e422287dd0230b2e04ac27750f98252165a832c51320c90fa61ea83e8a1ef12942cb422b840208aa85bc2010c7242da87ac3a9071143ce07b8066a1e3016418f9050a14b189c85250ef8006019a876c6cf0e1143ae0108068a1d303a400d50e78d4e090284ac2012129439618a882486270c4c41250e38c724262870c08b0b2d437e30b86350cad43760818066a14f193c85350db8d9e193c383482190421dd2856c2dd217914ee29d90ac8f67018c14287738ee60b1c40387b2a1b314cc38550d78f5618043e18816a0ef016c83b47a18f42)) (q (ReplayFast.packedGroup 6 0x3b0c01d851308923d7c31885fa9b8b1dd403545139d86142c77881951c82093c1298f1721823d9a224c5131d023b0c75a81951c823dc47b384491ea203fc8bf8dc49ee306547208eb5085a03f46e2d1930a163bc40ca8e411d6a1dac3e68dc510263d9a6e2c5131d023b0c01d80031b8a370c31184372332100c23d84a920c9144e761803b0a263d9c87991171ee2462c38e8f5ea3173b0c01d90f30a1e18c420150f38a163bc40ca8e410a263d9c31c8eb504a6106423a876b0f9a0104115918b21e63c5a8c5c50b1de23b0c18281931da143ce0d28ec28a27188c761803b233211647618623007610dc20185132332000c04a849f0925434e01b90d28353008421181a8909300d410e41738ed61e1c3e6876d040245ec18281250bfe089442481729d873b0c879918b1ecd46de31891b6a317142c77881951c82094c0108eb5008203f43d09098a1e743cc00151758072430289cc261043d439e1c486d305b5421e318803d23153dce01c862f05fa087a3f2c03707fd17ee21a91388a1706547208eb501fa010487391752372000c6e28dc300ba3dcc74080370bf61f947af84351eee0ffc252850b04d91f96391825d1e2d17ee7b98e810bf646e41238465090211ec2448f510fca0fbc21a90871ebd464e0ca806b1c81421e0018dc51b8612a434f859720821b448c947e580ba000c0ca8e411b8a370c7bb84a90d4e148c25d85971f961f943f5853906021e1c3ba90871da13dce00185fb2372091c0ca8e41003e019c8de876f08ca1f9c7b986b509763d422fdc003032a17ec72051bd84ba3f9478b84350e463d7a8ddc631007a10128dcc247000606547208f3b084a008c30b80670eda1dbc7e287e707d20f9c2328f730d6a3d448dc903f1d0146e60018f730d6a3d442788f3b032a39042128dc304ba3c5c38f8f710c5e12a434f84a5097a41042eb90230e7e07442e1517580063d9c879c6b11ee5439e001900d8c9601748734f6f84fa0e222fdc42b092f127c7a84475803e010487940038bf63d7c0019081103e11d47b784971ece18d480690790cae3cec3088615007a3dc42869175080517ee001876b0f9a3dbc80681951c8217ec7788045212917ee0019081103e11d47b784971ece18d480690790cae3cec30886150e4600f47b88f1705ea097410f453184ba0c4a001c47500063a0480681951c8211f6081806a88eb06547208419092e3d9c2158f51085a3d7c2128f3b1b8a370c3188fe5007a11d423e84030a0a12742cb452d8a6214b42cb4003892e3d9c0ca8e410006106421584251ea23cec2408fe48007000c80681951c8246e475a804100d246e475a8f6f092e3d9c31a900d0ed64204414881f0bf6195a8dcc497228712843614003832a39046e28dc300020074001802300423cec7618631236a3d448dc91431d6a3dbc80681951c820a6406d877d0ede01aa8a1c631010e015c7fb8129094e12ac8689065228546e60ca81091c8146d621991a28bfb207c840806a892f0654720849702123d4425085fc8893188c22491a2a36300ec88b51a3806e444a24bc5fd201a06547208dc51b86015c2508f51092e010c0228ed11de241dc7af842900d61dbc8da87e72345125e2fe84a11ea2015c0ca8e411b8a370c8d88419092e10a420f8f5f1e7614b431190d10a1646de01e8402a3633dbc80681951c8246c4761802100c61dac3e690951de21dbc3f385fd09423d4402b8dc51b8646d48d1cf3b23463a0401a918ca36b1dbc3f384a11ea210dc25d84651fc946c62fe84a11ea2015c0ca8e411b8a370c8bf91b1003a008c00f8f3b1d02189421b84031fca3fec289847b04d945fe0ca8e410852107c8bf8f5ea36317f42508f51201a065472080670ed61dbc3e687b10fce46d48d88e80a36b00e48da84baa31b09848c651b588ca11a479d91b38c4646628d8cf6f201a425477885fd00ae190c8d882610481434625390d0a12b18ec84a51b1806617f48068293058e09fc0e7810f20c546be25d91ad8fce1dba2fec5fd1d69430613486250d3b0bcc10f45fd832a390407e900d1ede46bc74085fd003a000c01180211e763b0c31287bd1ebe1a743b5806b083210a48898f508d3b065472080fd05320104860469b8c7620422fecf6f201a0a640ca8e4101fa01048d6876b10521a6c2fe869ca35f065472080fd1ede0a64020900d003e02148cd91ad832a018c72051ab82ba0bfa8d4c45b0ce1469e1678324a32f190c21b907aa31f019c81e8228a01b463c8cb8f67234e403401a8e80a34f106412381951c82092c7788645234b1894331500da32e3d9c00e800f048e0654720824b04aa040c7788f170c8a403401e803904863b4479d8ec30602010c09280650ed61dbc3c387e702ee148c8d18ffd1ea1468e0ca8e410206468623484baa33f190c8cec4410cc5466e860876aa33310dc2005197832a096472051918ca209028c7c1951c82463c1258ef0a31f091c0ca8e411b8a370c12c8f6700ba46327d9cfb30cad45ee0258305045542de317821e832b06c40ca47a7859e0f0419245118af615020cad18f00a245ec85b85110f4e06528bec3a51f411e9e26986c30c923d9c361910d095a090475a87a71de145ee85b91798c4a11143aec6430cc5144685b802f032a3d7c6e28dc308321d747b38625222a087c2e884d31ea2106c79d8fe50806) (q (ReplayFast.packedGroup 6 0x164440b83eb0552001c123807704b20954413837f0b22329464b86250c8a429c41148278b061654932838306f20fac03b803d092a0ab41b88291020626bc14280e312251f6641387d907cd208e30787b3a4ae1b6a03bd2650f660f6c03b47b38016313c142837107060a441bc83eb055a16542c1849518ce11b4071844f1225002e0179264800f0fac93280070015113e1c18379089d002e1b8838305220a4c0058379005e113e62781071fb231aa005c00b089e1ebe0178c4e889f0a1416387af104619dc03bc03d005e319a005c5950b0632b463d8285006212546b9846d152e01dc489400787060de41f582a9055a49941b882910b2a07042c181c31fee1254003810902063f6464e40078072070c0e08ff705260074003800b089e1ecc92d444f838607047fb80670eda1dbc7e287b1058e0a1464d8c8d0c3606a42fd83e7194232c4930925d194a0984322844f20f5002e6568d73050a11b454b820d045e09745848b170666355a003c1c303823fdc0038d0100d61db43b78fc50eee1ec40058cad105635ca005c04300160b1c1428c9b191a186c0d4865107ce32847de9260801719946488d0b050a11b40054d01800e340492d52738942363292dcc9b083e128464e4d01850a0b1c3d78777014e26be2509260905b172491247ad808642ca1f5d26506e20e0c1488595038206f42c1859103863fdc0178039092a0fac6b98cad18f634042368285020626bc48987ad041a2c2409d8b350a3207e40d98b21067a355a3d6ca970496096469c8db10c8a09021f5c5830b2a070c0e08ff7092a4994017801d06e20e0c148866507d61eb4627882d2322324a416c24b10591eb614287ad08da186c33b8afd152e209c14b82bb0fb2244c1f3925b18be107c2698d2aa4b7090432284d30d851eb61428c670f5a464469347ad852e092c54643eb807200bc0e181c11fee0074123820d24b60a141f58c67020649cc69382970c76011416387ad045149ce12381c303823fdc12e82611a8a35ac31a926f105e49c6410847ca4df0de41bf8419085610b46af8d651f963ddc3288fbd24db14cc19243eb850a06f4236861b0cee2bf44d78b09104e0a5c3ec83e707d604ec6768c5704c2109467c525b848e199401781c303823fdc00e8c9b189e186c4168c9304ba098464b8ca5084a18d492d882f193a206c7e29146905b0a5c31d8045105a08a2935c06724d3208483c5267a4ce0a6414a8d38a4cf16542c585830b22331414b8fe6a4cb07040e1801aa4c70edc1e55261a4c211ac2338c9aa4c332742368d5ea4bb07040e1925d04b2313c92fc02f003549760e181c10c6a006c92dc1c303823fdc64d801d005e313c2128657103e420492cced10942322a401c5b90752200a843c65100ba421a92bc2f50435495605281caa4a708bc1a7826ea4a305741aa81b6a49f19ec342860ea49b24942a88920a497167c7cd87388f731ee43e452498e6219b42cb43f189aa0fc4229524789c6157428c524585fa0aba921c2770559490634186790c1d48fe37486ef0c1d48f62e38c12a477182c30186faa47308bc82c826f06fa1ac415452378b42487291ac45924561232919c5a1243a48c67e085dca45f168490e922d9f82177a915c62d2362100c914c0bb03a9489e2c685870a8148960ef92239faa1772910c55f2415487e26290b4a43b0e6404e81caa43717245355219883e107471f4f399e4e38942158f38a42f08bc15552158c06182434a86c2a4270ebc3a351e98b8247a2157c62f04410aae15783770555484607186a70559483e1178326a41b408c2774b99867a0cdc5cc520b82ae1462904c7670af1481e7c090c0a40b167c4005203828e4806275812ca3ff0e8c7e351fd8afa15028fdc055047947e68678f7706450b961c9833f05c947de2308092a3eb0e6c1cc89faa3e718ac10e5193825e464a8f8c2f70ded1b5636a84eea3df18ac10d51ed845e0aa28f5c62f0c561d2a8f4c3af1f8d20162d48804a3cf08c400d51e589a61a9c07184aea3c7118406f8092a3c308e482c51df8df23d8a8eec68723b719f430751d9908e43028ebc3970dca1cda8bfc3ad22fd475605980a90035474e16782fea3a3161c24951cf9f121cda8e6c6290805472e28d858d09253ebe1cb8faf0e6d1e763dc879ca2ff16cc8bf51c98c5a10028e3c64b047d4716273812c8fe71e5c3f9517f8e9a45fa8e1c62b043d47061ce85ad0ce61ce28dfc15505fd46f640089cea373104430751938dba0bfa8c5c055003545fe3458fc6a2db21143f885d8a2771a3405b8290a22f15342f05115a0461bea87ac0950ce60a427d7cfaf05c543ce2b984faa19b169436f8736a1831b7c7c34f2f87ba151c797508989c2149a7facff508dd073609d81cca02f191411f4ff58fc61e4a7b8c62f0435210e42087630e5111c642187e308e13d9e01c82189ebf059c37f83249ea308bc1534f3b8c4a3c5e017821c9de3111488a4ed1808243320e9c03302ca06f40e985969d8704240354eb58df61bd416790f4832b01548b64003832a12b40014e81903e195a720c02121d61f4c84445fb89f244ea285c011011a3fd410f44978c62111c8d1444980aa405a0cacec3034a3c5c22481951c823ad4020850b1de2125c76883051071125e0c98ec28893112479d8003032a390420f84968a271dac3e688128893) (ReplayFast.packedGroup 6 0x17dc1e981fe8edf46bc4d74637831206da1f2c37906fe402c83b832486571df41c181c106f2070c31b83e518be1dbc40882a918f60a5c7fb8c5f18d6313c2ca83790b060dfc2478c67083611a4637900b20ee320c1958c5b06162d8a3b7c637000e1aac3b783e518be1df431b838303820de40e182a918f60a5c7fb8c6b189e16542c1848f18ce11a4554866116f11dbe1f28c5f0efa31ac6278637000e187c2ca838303820de42c185910386091c1248c631fee45d48cf848f18ce315c28c8c6f08d213d435582a918f60a5c5c043e5800e18dc30f877d0382070c64b876f048e092c12a8c931a56348c7fb801f22ea467c6588d2719da34b423483e50fb6066c3ba8d05008601923b7c77d192e18dc003876f1926011464d87791922019c3b587cd212a1aac6564c9b8ede1df464e81c10386107c7fb8c9a8edf18dc0e081c30ede3fdc6504811902218da650c01f0efa325c4088ca10f4232c6695841f1a4d1e8602287a1212932866c6841f1ae5204635580068edf1df464b8637000e1de4355801f10220114033876b0ede1f343f390951b1a46846b948119a56349c23491af00d518de3be80090382070c6528c731b0e34c46508cb11b6201141258103003e11a420f80670eda1dac7e287cd07ce17e44088636996301141258103003e07040e190950f524204033841f19433fdc6b54b09894233623bec009194231cc1c18b0906f212841568cb1194a33640428db105320104081801f01b61df43b78ed09963091c12591911a61328635c80069923007c0118c9a96131abc0034637895a336208bc0392489002600381170d5e00240e081c30c6d045e00481c10386045c31bcff703430684212842b1abd0686635841d18cd045e004838306f2045c6278c7b0942314c15680f905320684123824d2322317a0d0c1c30382006c0de84d3098a23dc46489230412065e0528908822f070c0e08ff707060de412c8425193635cc081863509420ab4666808500820a64269901911ee349c12e926e8013045c003819719222c2412c81c1038606846c18ff71aca002481f41a18ca632440038117161218dc3638c97003e09640e081c31fee32846b9863524e2195c30a8d770342342c02188270ed61f3484a8cb11a4d32d630686949963001c0e181c11fee32c46bd871903663512658c533214a15a47bb41a183820de41bf81bf034214d40c88d4523f21c642b490a51af5328612c927121be45346c64637803e09640e081c30cce1ab4324847d0eda42047e2881f0c563fdc650860f1afe40fc83c85fb0c6e36443678d94994307040e18ff7003600e467b903f19e52c2612c81c1038618ac7fb801b1936007401c8c8d16121db48408fc5103e17ec86f9079196232b431b86390cce32d464986cf2081325e08481031939324600386af022e09640cb81c1038632446508da30c6a3fdc6b29079103e420423a84a119a9324600386af09a6128421d838306f20dfc1568c9111fa24849338651048a3ddc7de853304ba0c92648c0fd0206322a08bc197000e0e0c1bc8c4f18de324463d8c97022e10ec62982ad01f20a642698920992f1de46338c4f192e31aa08bc6bb06e206f41bc81bf022e17c40ff81b307a532466488006992f40fc234810722351de60e081c31fed065e0cb877899231ab46434b09a4b226ba3bcc543000e07040e187230e3a1c5c7fb8778935f01ac23e810919391de62c185911a8a35dc6bf87791af5065e2a1800707b61c8c38e8717135e09640cb49af8b0616446318c7f190e320c3bcc627214a1b3c39e91f10a31065e0038723135e065c7e2881b21be3b0c3bc49af80461c5c38e86170eda42047e2881f07d2437c2788b0924d218e43568dd5135e374a584cdcb1b9e42946e34779961232746c684750ef12c2624f84a1195a11d4670419784b2008c3e78197192e11d481f8cc9094235220cbc47d191a065c0348043192127de17e8164935f189c36790a51b9e3504415c66720811ece31487b2904718a422387b388fe1002304c24f00d1086e304869480131f6c3ba847c800f001c9328009005e31da004c00706e20e0c1489265007a35bc654801d007200246d68259084a086c2568dbb0c6a441c3d9421b800e0dc41c1829124ca00f46b7801d195200e40048dad084a096466e84750eda42047e2881f207e362c86f8077893e36ea004cd6f020601dc004841f0846362c6cf8643093e12847de8dbb19ba346404282990082466c41340778c4a16541c18379048e092c12a8d351aa6191412080770c1e19c422490b8801335bc67e88230eda1dac7e287830f9a00243128643043611048058663000609841348d3500da354a10dccfd1ade06f42c185911b3e14641f284f508d2362c21e8b2f014a27da004c625001201140218d351a32098483b821b1b3e0b7485d48238206208c4138d9f20ee3462413c04300c5208e23e8ed1085233743d9c4a11b151ebe20c806a800f49940179265000e208c3d7849f050a0dc41c182910b2a160c2498c6b08d6041c3d94823800e208c932801d0382070c24f8c9d02123fdc64d92610c36107c88d83e69047001c24f9265104600f493048238b2a160c2498103050a017c003837107060a443d9c913095a04823bcc4ad19a10fae236877880ef0dfc2c890a70f65001e1b88383052216542c583790b06)))) (q (q (ReplayFast.packedGroup 6 0x32a635b80d9048e11144088ca90c8a32c2654c247088a002400785210c3e087c1bf859119aa337417a8ca898c7092c6314cdd86fe164412384450012003c290861f01b219f430786db1ee606da66ac2470c3e4672654c6db23b5111601a844498ef48fc17f49f78b2a162c7fe84ae888b18ac147821c81b30364123843d088a461c228c11900de002206cc0d9087b003c015800881b310f40d78d4f01b20924698443d835e036412b824d1a4503660e081c3009e006a038c485209501b63e990ea800f01b40078035000d01b6038806d1b16036421e8dac81b301b46c5807101b231dc2288d9f13ee1c746df49f780e201b46c580d918ee11446cf90150e46354a06cc0d91ade185c3298071083201b46c581c1037a070c011843b0ee6006c6cf8cd5007e390467e80690eda3f141f490a109e227dc6df40d980da362c219807080ef14544fb40719a0233746808d191aca35bc680800f00da362c0388d5718ee007c6bf8ca880e335946b7806d1b1601c407a8d490ef101c66b98d0100e601b46c58d651ade01c46a48ca9010a35cc1238d7b1a6a340401f8c771b2a1dac03b80d89b2b340401f806280e335cc1238d7b1a6a35946b78d01007e003c0368d8b00e231dc6bf8ca91b23021414a8d8d81b243526bfc631222535ce6808d731aca35bc0368d8b1afe03d407b8d49195101de14d80769aff03346bd8d351aca35bc680800f00da362c1c1837106f20a9c125829511ee047414891849af701746804cdd80ae337268cc05b1a3135de00f8475010a03643b54d7380a231da6b2cd0100ba34d46ab8c770496008c6b28d01007e01b46c5838306f2015c02d8cdd054e346414a80fd00ce24843b5811d01b202146544d659aae31dc2128023084636b46cf8d0100b6346400787731a6a015c66e803f0c4a35946a98269233d35961258295060a3b4481e82249aaf01446804d49806e12048254d45837a070c696c0350185340667b800699db00d400d4839823620de01580808ee707040e1805d003505ce2ca81bd0b06070c06380c1006e1232036c06d195207040e18035003600fc0b98d2d1a6a01b46548035096216540de85830386014402b8c7719ba03fc41b8d6f091a008c064827f052a092c3b98066906f016c68c805719ba014463b803f02e634b469a838306f206fc41b82a7052a092c50d8aa7081e2ab40b78838906f337407f8d1902e634b469a806d195200d41238ced1b5a18e441b8d53052a204c3d287a90f624204163806704fe008483382f319f933b668c8cdd1a6a0e0c1bc837f086e09a41538d5306420a541828b6082e734b469a8d01007e351463b842b083e10a46768dad1ade367c68c80570f7a337467e80ff004235241238269104e05cc6a94d498c4a467a6a2c0511a0135060da82fe9a5b01746804d0584b601aa680c06d195233de01a926480db01b466e809500ae001a036c06d18ee0254028800680db025403685ff80ba0022036cd350496025403684b10b2a160c249842b083e36b46b786232332003c003406d810a03ec0208d3500da346400f847504571dac14a80d880db34d400f80410bfe33b423a876d0ed63f1467b87cd04560c040364cf78bf218e431e8dad1b86433c21b910b1add33b621584291b5a41dc6cf406d808207040df805b032214fc001806d0336354a2ffc24b1a690366100877b0f9a08a411280d90bfe05a43a94cd59a6a094c6d64cc98c26094c32b4c8d834249ac6af476f8ede323265dc5ad073a1ce2658c24b1a8132b67bf83ca991b32340de81bf195a133c0ff4cad89a6323264dc05d2321323664d8c8c994306f40df81fe99371dbc0d986ad0d5e06f42c58583037e17dc0ff800900de048264bc24b04b234c2646c5950b1612ba643c35307a5320e1e481fe98ff03840904c6384aa348a627c29721364252408c0091022015c629495f84fe0d54110487f837a06fc2fa81fe9023313c3bc8009007e021402e8c5f1022452c63948118012017402d8379019a0e0c1538c5f052a2044631820118b6313c042803f001e257c30f887f043d318e62d8c5f06f20dfc631832104920c14551487f85ba160c2c8919f22ea0bd46378c570a3631fc27b8125004a21fc4d7cfb10285257e40880090706003c1b882910a412046004805d18be0a541bc80cd07060a9c627877906e220444af829118ee0a1448481210d7a321a4afc811019a16542c586ab0d7212ba408c2470012017462f8c4f010a1de401f8c730c7240623bcc5310ef203e407e8c4e8ef300243bc805719151df601081a519191de6298810318a61dbe02b80088a630144004444f809240621f2ccd9052a34c2189c5950b160c4a195c1c1038600c400d43138d5612ba004c00b0011098e1c18379038606fc0798065895a0aa2004c1c103863fdc004877d04c6361c6398c97194a070c0e0832b003600746b5841f08d20c4c0328d14862732946c38469083e325c2988d4f04aa1dba131c0070d56001c30f832b0efa16541c183790b061de424783e504c60c4c8c8919f214e0ab48b8844f192e204435b8d989023204435b8d7e80cb010c25d91ad00c920464b284690d6e32ea227c58b0b2215042ca8583091e313c6358c6718b6113c6378c8308d214944af43e58efa162c2ca84af037e0cac0038371037a0de42c182612322209435b80e307ca) (ReplayFast.packedGroup 6 0x315e0c7913498a716c426185f68a5714ac0ee49af810a00944d74b098a8a3e524afc3c11ea120e60c083c30641204615482ad010e462a3d8c39121991df62d681ca8eef116426184928edf072c3b5c797108e1ce234dc05520a117fe26884ae8b231a4c3a4458b8ed2077a298c4c52205144e04f81ca89a3015c82a4485806a0a3c110443d88f2121c2cb43e5821e420a189c04522e50b1e21f883884c700ec8aa422b8b6e116413640d981b209641258e8c81b337b41268df680e34404114406380a60642003c063000e098c115831280c701c4031843d18de08ac6358c73084e098c62981011022036400381bd0386144c3b98c5f052a40cc84c8c670f4a122c3d880c904fe0b1a115c0070d720f94031843d00e231bc40880d9000e31cc1158c7b0c6a1dcc268803318ce315c228c42121c50f96031843d04c6314c0388c6f000e317c0248c5f1022134424f8c6718f60f9435c8c7287cb185c210883084c7015c2288263087a018c1f2445180c610f40878810887b1144298843d0b15029e0cc854080e306c403180d900e2029c1f2c5130ee5029e21a8c67088231cc30b841918be18e4819907918a620643e684ad00ae317c31c8419038206fc63d8831052e012c113840718b60c040c8407180c601c4408810f014d06861928fca814f018c0038071034231cc05383128343018c0388811000e42c41f2811d034101c603180071022144c03843e580c62044003859118e60f9402b810f090a098a1f2c81107ca0c4a2c8c063000e20448588c6701b200d43b9859118be043c8198c528b23018c408858b80e2001a289c03510210f961b881bd06f206fc2f8811d03663f6c0ff40a7823a2042038c1bd0386030434680c280c7018c00385950b1601c400480570d560f94257409b80ae098a038c09b0ee601c402b80a680e3001c03186ab0b2a162c2578007013601c2242c26108890f9600386b900c5029e08782628137003c01a800880c7001c04d80a700c610ac2128777006a1df2031c0a70136001c20c90b101b235ac20f8d8700c601c608e807080c7108c6cd841f1b0e008c20c838306f2003c0198513093e33e46d884a119b20ab402080630f421dac69887870ca23ddc7e58fbd0a460c048598d14814f029c4af8d31008a026c1f28d6b0046036400381bd038616440078057090a3364033876d0ed60a3c7e287cd019244cc23291228b2333dc04d4513821203f45848d86890b03d408480711b0d0f9600381bd038600dc34d40a78136001c0de81c30ede029c00e80230eee17fa053c76f013612140538c910ee600dc24f8d5e814f026c631809b0ede121405380d90382070c7fb8d271916011466680fd07ca019a268c62923690f9693383e4814f001c3bb80d9001e00fc02e80572096134407a80a700ce349c2898ccc890b1dbc04d80d9000e06f40e1895f0b22003c01f805709a212142ff44d189a234aa2c8c95f0ede1644648c49f1a56011406c849f095a134666880fd09a116464af861707b61dbc04d80d91916499c2c8804107ca03f403343e58ed642043e6881f22e60f922c8ccc50b22323602288309917017c06682630b2203d408886351a5601146464c63806a1dca4afc773006a026a2c8c5950b16160c2c892731fcd1dbe04d80350edd204e6e287da8f67185c3bdc6390cad1dbe3bd809b01b2001c0e081c30ee61ecc232848b0212257c033876d0ed63f143e690251a4e204c00d80570edd257e0e081c3007e006a3d9c09b0efb001c0e181bd0bfd1dee04d805f000e06f40e1801d004600843b9869b19e618ac222828f04420bcc1374777890a122c6af476f837a070c666869b891617fe14780c889a3144c03344cd88ca11d630b83e684571abc00340a788661eca04dc00900ae017402d803f0ef2017c003809b04de029c24f80db01b208ac23a8ce119b2331489b8ccc88eb11d43b590810f9a207c1f288130d3636c21f2cd311a72437c69340db8866036a115c0d9000e106406d8c91099a08ac2128d271a16204c3d49081104d08ae2668c91194a345469883e50455133666c84251999029e02f800900ba026c137805700b600fc3bc80a7099a33642158cd0899b0364266842b1a1e3274695801f1b2113366528d151a620f9400f822b810a3632053c05700b6017401f80d9014e329468a8cd91a620f946bb40a781b200fc02e805b00ae08ac2ca858b014e12ba115ccd11a1e32746958475003e021411540a7800e199c31586490c1e015c02d805d007e03640538cc51982322c31c801f00ce1dac84087cd103e41cc32b8ce90c2a1b3c67240a780ba00fc06c84750eda1dac7e287770f9a4264649801f010a40fc69380070c56003c4af80a708ca102c7f2447580ce11d43be40db88fe3f9204dc00900ae01743bc805f01b2026c1f2926701b6015c205849f024223f206dd2670856127c695829519a1026e1bc800900ae0e0c02e82a7007e1de402f81bd037e23dc50d89930242133426384d1082612c47f28aa715522abc5568c910b5617242a585db10161e3c2e485ab11ee018c3b581f90ef62a941c783b70396489404d80da81b3001c123876f01b2325c22285fe81b30364123844510211dbe06c8247088a20443b7800900ba318a3b7cca9048e187c2228009001e087c897876f068a103c3854ca99952091c222805b0011)) (q (ReplayFast.packedGroup 6 0x57a69ac6611a694b263c7921ca58f138c28f851b0aba42c2962c4eb0b2d4b0e17f92bd20461bd2960c4af08be46e295fc4ef21a1212642492bd8c5e0bfa94dd1f70035415e3ef87ed08de15dc27d503f88b21314257869f2535362e1678d8a9f633ec481f4d5fa0ae0b4c6af52bb85060da295cc62b20cd4ade2de86890e95099633984c504c94ad60a8909aa567054417f52b1a2061234957c03720c54ab682a800f20c54aae7c48f86a55316dc24652a78baa487a952c64d0e114a8e94f82b717294a863c081428eaf1d5c0345119a23235aa94fc1d9169d3dbe2c9808f08be3dba94ec6270c421afa94dc4c5095e1a8c307924f0c5a123294cc58f0b021462082c1051bdd4a5e7cc83caa52b1c04949c4e10a57172c2955291a0aa003c826528f8cb21b0a946c411250149c60c291e083b307648ba4f51874a0bf40ea4dd59baa3d420ecc20703b1476e39683a51d1a160c8ed41d986a6076493883a525170efc3a783d2a5130e9437786910e894a1e3a7868b0d814a1604f81c6a4ef0e7428941d9a4ee35940ec83bf182d3b6e12a825904963b6a941c6a705553e2e1ce8f8aa503477492dd05b0c1d07660ec91759aca305a8a6c3a522990766103928124ee076411d8239042a496c8b4c72f0e62183a0ecd28124ee07d40f78271189a1a9c8278f7f019a193c5448bed142a0ee41ce916922ea1e6c3cb81d903be211c0b3816f0b8a4304624908f18894a0693b86a71f5945a61ce9168a4ff0b3c190525d812a497293ed02107111dbe1ce85ad0edd33ae64480fd19d549ee84d9152a4f3319412b8c74a4ef081c93852758cb6183a939d02120aa0a42938cb9505762bca8ecc39d1f161e5c8ec526f809a020400880f2a4d708ac0c8526989de165a933c2eb0711498609781b683cb175484d81e5095e05fc80f525d8eca1df287ac39d21e9496e07a8f911e06070c3bc801b017a351292cc0532041495e7bf92558c8a0aa2925c2ad054e192c0278242a48b0efc3538fd0a2d7013c8b5522b84e23f5a910c3c51f193f5e1e28fd69b9716ec6e552138b5211ac39c520b817e16fc88151cb8b6e472a8f8c3910e6d476e17a874a9faf1a9c7eb51d7832631ea8dfc415003546be3a5923f234309e482d519f9ec212428cec22f1071466e15a8b4e8e931a243a45199871e144a8c9c0370a31318e0c881b6828b0664929414186ea0df46314005828a00140a051858baa1a9c8c2519185862d3a8c5d24300354616078921ea2eb1df4289809518761a348be5173830631ea8b8d0bb03fd45a67c0878f0b5a1df439c80950ce645f28aac57b23a143d67c0878f074a16b4652877d0e720df487a514d82aa40628a5c73104ea0e2289cc5d1243d44de1ba836b05fd44d615e8b94a21f05fc8875133809a020280cc0bf203105e60bc91c4a13703b484d506b8abe138c835512f81ea07fa891c3bb03bd43a67c08738a13303bc8744f0383820b447c64ee78b5a0e7488c81c881d703ac84c4ecb9dce3b2c1828f0282bf057c914511b81a60eec6cf51199f523e1a2c3c5871afd43561a090d4a22713548b7510ba0aa003c8295107a0ca0bfa880c6f505fd438e0a6815f0035435619b8ac4a177060463d4dc78cc2371a85cc3ed092142ce32e86c2a14f336428e5057874e415a850c3b5076e292284dc0e700354266072801aa107052400d507985a61b6a833c2ff0072087282dc45f0ce14146168801a9adf16dc1f68d6f0a2d40fe59382b716e51dae1cd85ad0ed635aa81ecb2706aa4092819c19b18f540961608acca03316fc0ea500b888a0752617cc2f100a2d027bfc2a91efe0ab20b9c5830b2a05cc2494fe7806e114a7edd15f071129761db83b314b902468a8827d0122124a7d8c2bd05862c0a7cac03520c53dfe02a82429eef0b141618a9a9ea32dcc15d8acc9e770b4c1c44f19871209d43074e8d874a0b9a720c0370809375616282bd155d374e1f6848c9b9f023413e4d7b87da35ea173c2e70711372e0b181d49b8f08bc03f826e9b8709d48d44dbf87663e6a6ddc767079536c61618b0c9b5b15a49054da38cc21b0a6cfc5cb03bd3666260901c9b2b13048814d91875602fc1484d8d875602fc7d04d8b87860e226bfc2750ce135ee2b4851c9aef05bc6b9c5cb03b935be2c6848c9ad716b490e4d65858a0b0c5798207169d357e107860e9aaf1a7c6a9c6a30c1d353e16791689a7305541d381d49a6b132c3634d318ba212ba695c6a10d4a183a285c1c30a151e8612587a0999318e46644d278722492a304c0450c11348e20e91069a3300ec82d4c918c5a3242633c45918cd2c262e38b089a2b138c91048278042209a687c0f907d5342e1d391be9a030e646604c938b9e324a67ec5cf18a51df61ce877c8eef16c43bb42c780a20b1a67cc62f24ad33ce2d291d699d3108c85045fb805217ea672c62522713386126909899bb3c6438887190e2e3c2a63dc5d518f51216315848484c718b41314cd9807a461266ac5c1242533461358f3a999b01747bb4cc5807a419a660c5ab24a932c62d583cb1f324952654c16103a932961ce85ad0f1e3e040e491931f0d32761d4815d0de20bfa64bc22f20b1324e22c84c3095d32461fe85bf2455322e2d3921c8a2716ac2894c7b878a03c40f24c67a232123a631c2d11021317e11986a51f59316e2e385a10bb9) (q (ReplayFast.packedGroup 6 0x247e07e81011c4d23ee51993a9148123d647a891f26f223ea775c299052a3baa47ad38511e94ef630586030de9482e34684c524154eee029804d036d4ee632a872896bf20b49c683bb07722d7a50dd3bb27720af41628a1aa777238447382b911b94ee652082bb14414e469c893b7944229041598a32a76b28e451e8f0927671ec41c88f9aa76319849d7d1bb08a528b69d78a2d057a237a9d7c2b5058623822c5c5c9076e162a9d6c2c32757154c4765397a75628829c9d393274620149cb53ab94660b0447353a9856e239a9d3ccad03bd4e961dd882c8673288419c8a58a74728d42aa8a389e130cdc51848fb91f62a4a76cced91e123bd472d8e15004e040c3d053a1897212dc5bc539f8aae154c5f94af9896e2b4a48fc91f154a0b0457c48fb85660adc47d539d8aa624529cdca950aaa2a629ccc59f0b3a166c61853978aae29ca9c1c2c527054e5625b8bfea727154c53b52258b960eec9125391a71a4e3e9c78a1b056a28629c7c2b9057e28b29c6c5c9076e48929c5ce9301fa38529c4c2ff0d9e44029c3c1e121360b448e25101a57a440247bc7f10bc123d647a8909057e23da9c2c2c3057a0b145465383871a0e4448c53818cea349a9bfc661201d4df62a6855715ad4dee2e3852691eb0ad415c88f4a6f30aec159890ea6ef005c00781649fff116405b84c71ffd4dd6257859709ca34aa8f7c3b715111bf666c91ef0dfa12429b9c5b920361d1a9b8c6e305c50c461c48311054d4d8631786f698874d846218bc6a6c31b849b04d158b7634529b7d00306313ade7588e9d0e423ada0e8c1d1091a414a9b6ccc5044218ac246536b81ee39da031d36900c50cc61988ac515760cbc56653698032005c07942db85b60e229b3c34d07a54d9636b82daa6c70b34187c3b9061d07361ca85a703994c260bd9308a0330eac80c4ca98b760eac05c8ca8a6c31b7c5df535f9ee247bc3a2535d837a08aa86bc20121ae089a9adc3910e714d662748596a6af16ec13653558c9a20f26c8c22f185d19be27083dd09f5024633780908f731a346c84591875a1642186c2cd07664bbc3dc830ca6a70eb41c45351845e0d3c41c534f8256165a93ac65f24e90b8e1ca82e325e11c9e38085490e4d4c861d09320a69b417c28d4c438dc6310a9a5c6d30ded4d267d387c68db31b6427582daa68f059c97a5345865e4bba9a1c68b25d21d129a0d34117520cdc5ce5341867a0ccc5e9533f85ae0c8a170c2cd05c1430e2bd90c2a67b08bc1e08faca67713b436d5339a66a041c0848de6a66f3aac07e8e30a66b39dc0818e30a667006400980c28e7719cc36e873aa6633e6c7ce532f89c616dc2af851aa65b4bc47d48cf2a65706048a942e382760b8a994c02b01854c9e19e83caa64b1a243a1532387662fb23afc75f04dd4c861ab83d2a63f0ef41a583d2a63b190c307531b8cc20fb42b48452a63316f43448530a56316f4344845925614c5e367923b0e114c560668167261f4c3c4af531386ae4baa988c2a9069e4c3e1be8c96a61b1a9c90b4145828a325a985c6ff20d9099604a8264a6130b5464b5307819a257a3afc02f055d04c609881370ebd4c1611c82a6a6070b541c45301806a4bfe312821ea5fb1e6440050b989aa42e297dd2d30b1a407297cc797108e3e7297bc18925eb174484752f38c461472978c3950b4e04ec0e452ef87660f2a7d3c39d0b5a1e3c7c08fa69aef0ee46bb52ed8dc244628c4c6030ded3e9e3be8fa70e711e763c781c8866b00f48c4430f82de172c187879d03b90cc61988b9d06762f4a198c331066a2ea2975c3bf07a50b8e3c882e2a5d30a44973c035216d4b965f6870118914b8e72c8e1301ee3a420a0cd2b02814b8639e924105a6342a8cec2cf06924b7a8bac355233907660ec9174a5bf073c42452dd802a003c06252dba2520bfa951c3a90de216e43a54c8783464a0a0ecd2a3077e07643a783a9190d4b662db84950b1a147a941c02f259540f6353921e84a309447074d6584ee02bc7d24c2f81e24a0a0ecd2d9185e07646b2903ca5b30d4c61752d7904a0aaa96ac55d09c64b4e1f68fcea5a319d43b54c2f985e45d28e7d1cf07954b3e13b91f6a3cf42648f34c2f83ea30ba966c3a71b96058c42452cba57a087294fc233055540de39890369cbb138c2ae85b707da145a617c0f5185e07fc6b28e5d13dd4676167919c9cbb07646b28b27182a35ac3cb8847254620148c28c00985f30bc94f82c1189a0e7c95183bf1cba0f4a8f3c2ab248608e400d4e5d859e4a8c1df839f25a21b7417f81930346057491c92d2985f4a8c94f8e5d0d4e30ba72ec09d142930be94f82c1259e0e7c95183bf07a64b2c0ec92cd23ce2bcc62692d5142a1dac6b586730f2e211c61783bf05521c5438882611cb94b561cf92a3077e0f4c1608af303b228543b58d6b0ce61e5c42392d5185f0df414e82ff041a083c0d1815d04de198435e840309221b7c61752d58ef20e7c95183bf1e760aa411987091cc2098438f8e7ea3cf0e7c1df82ad0556490c1be82ff02b205240ae92d523ce2bc296ad1e725a71b7c57252d1a2322852967d29f0dba4b32965c0f503b20e7c95183bf006a418c06092cb038609dc9218f3b041e34aa79dc72f1e754b3650a91191899192e32582aca597418c060801504ee490c325c2a70c96090a0afc5bf074e) (ReplayFast.packedGroup 6 0x509659d927716a12cee59d90c116693306a12882d06b6259448d8cc111b5517e066944f28b2381ca2ed39b28b64f7c968c2b715624b44554545b8aae2662a2cd39928af381ca18544f80aa515a9efc55312013fa67f4874f0bae4fb41d481550b8251440ea42e987521cb40de85c107120ba43a552c3904a0aa292bc18924fd3fa62eb875106a60e7c1e781ef1fd21b0c10d909325720df41678f7f281247ca7f4c5d70ea2026c1a981ef079e0e7ca27837d059e495c290d4090a41306e25c84b70aa6306a0a6d2c3029a0e047f44af9a7be2be447e54578482182ca2b4f059e0a095412b8e329e0b385412c8f04a8af015412091fb0c060b3c37a9066a8ab0ea42de92b1256e1a2491a54539e5e1b0aa26d44d1c4e040c7364e0d84ae3832849c62721261a52a28c03520a5513e312866320ce182c37a544d8212041c6ef4ee984960964774544b8d6e1234934c6230805026e04d820724d151262cf859b1815511e4f98c05013e2552a22c3a9256e46ea766c7011d991f0e3e187caa88717744058f810f1e20247be9441a882077c1ad83b90e722fbaa20ca3f243a263aa1fc91b125a4f4615a8954a4d3026c33084cb0d8619cc00385d7094e12ac2049269073e1d3c1a8826f27a219ec927943d1e760a746e7543d877a0efc7e553d1880e46ec229839f27a207d42e152698bae132c04d86610d86129c25584070ce6001c3a883a90e821cf493483551a160bfc9ee81fea87716842ce859b13fd29f62a6855314f948964b888f3244a24b2a1cc5dd0bc217242e384b714f150ce6ed81071c2550c655993a5145550b61d28f91064e4f8602a9272a1670b440c84ff18a9a154c6204f1991e64e344aa473591e625dc48d89650b921cd272ac3a91c2f48fc3a5414da4d24b0a04dc14d080e102425584a70996175c70b8e55073e1d3c1a9809b1e321adc7f8845327a2170c88990b304394f4693493f29fe318a47f8840524d250c278cc09b0e9e101c02b84ab094e132c361865d1ec23c6204dc77301353c661a9839f079e07bc78c85810b861244043906320aa41447c64f19a4d24b0c0a493d5003649cc04690671e761bd272ace17029a132c2eb87511caa1b0c3458683043939562eb87510e1a102426586b7088219747b08e551db707fc9ee93e09cab015c2539437209a00242eb81ff033606940f180f101ce414400d812d09da3c6447a4e17829a101c20480570956129c26584190bae0564a1c839f0e9e0d4c01a8009285a1b0c33994332712440402b800906a60e7c00e83cf03de3ceca04829d052639549e88e079db6383412682571c0d383676d8e0d0492385a72ace5520ea38a471787191c2541d66f281071bc21c646ed4e558212040c73a8e5520ea3962a16c6b7285950e60a685d703fe03c410988f4a86f16f4246526985a249a2a1ac57d20f132d63038cb4a867004c1699269249e170aa18d113249e408c95c542d802600d48cf85c324d200e4961526987020b4c934414d880e102425584a70996175c0fa814d285a1b0aa17c5c10d161a2482981d4a85b07d40aa8751074e1704805414d874e1adc7b0920d002605326bfc3a720a2438c17f41d18b7e12320a6c3a70ea248342e0874b029a075491f8d7f03a148360de875128561704906874aa85706f43a8870d0b82165aa14d3eb24c55096a1288dea84f1adc32d865f2342183aa12c8c31a0223aaa11c09f12f550862e4876903b5507e35b865f24b5507603f9250a83700d40644bf58aae2fd2612c557184950665198d011305505e05a801aa27b0b4489e53918b3e16844d0538fa7224e3c9c683bb15493c5e3158f16a2570b44895421b8c06086aa0ac50721a1249e48e8d77124d504e19b8d26940b167c2d0859d1409504646f82bf272d503e3759048a81b167c2ce8962a817114c1f683f30d295026008800f01e5501e25b8bf0a80b256425b8c1ca807057428c52b38dd64aca78cc3a51e3150063f684faa33f467c36153ff8b3e16842cd8a0a984315342a98c20a7fb083410380c894874ff478480a5056a399c6ef8e6d083e290a9fec97d27f70ad44bd4a45946e291415a8a62a7f3129c29653f78c564fdc34a452d8a5a15b29fbc3a50512084c9df53f596be0ce476c4f2f8c520ff252cca6114c629645328a670e023cba720c6291c814fce0d381b32585287e016908286730ce41a08337143d4ede5af938fa71e4eda9c8c82d27213f362e48fcca7e31264296841327df351400453a985860b149cd524da73e4ea49268553057224029f6c1ff01e223d29f5c38f071a0e444da47358cea1cd28cac05123294fa67ea81dca7a34e4c462c8dd120223149e88904a447172491181dca7cf0bc49f2c0a1013a261a178c8eb014a230a173c2f105cd4f8e589893d246627629f0c1e1036d4f760ac93dca7bf12e425988fea7bb052484d53db8c5a1bd247dca2d11f54f6635b865f080612429ebc54d0aa6301a859c68521654f560a4815921314f4e29b90d080a7014c02a927ea7a3172436f8734a79f4e341628a19858628629e6c1b30a314f2e2cf91f0a793153458053c7856e2dc29e2c49904d94f0e2cf859d18054f0625c8c1ca77f41441c453a9857a0b142a98aaaa727259c9c2c40712af154c2ab895692cf15342a98966a6f34e4c2e485de9483154c4ae8915100a25aa47cc33711f1))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c1d38163285e507e0fa87508a43175c03086b725461d4429084590b6e14c495483f903ea418a7bfc59f12ed368e25c82b7154d14862eb80610d6e4a8c3a883cf073e03b4251852101de46846d18f7f018e0024885815d283e400c79d9426a83f0aa41be82ff0dd6509a885c6250eb93dfea2881e29b47196432e8da31b96419c375860e9b970df41678f7e8a43175c03086b725461d441e780ed09460334a04910b03c6189429086610802372c2a1819d256a098493f52b5a8421784405878f1f02307a6e5c65b02ba14749dd86eb01e60234a0f452181da1482660c39d16512a5e7e5826e83d312dc25c89f483cb004c16881512595078e1d38dca81db01842eb94630bae517c361946103c6078425180ed01e20184a2f92b50216381c0f2854328ce2be4a34874f03d2241c54b821319812a5e2f0880b1f021e3c54b54698bae03c43a8927911e9519e030856903c941d60849074a8c71aec9c354618d124b4276dd27925a107960f784a300c2175c3a881e51db5517e03085d70d6e4e1e95192d183de1d4295ac20d19834ad49c344a380c2175c25192d0983f281460f8cc1243a28fc41683b91639515e02b840920423cec307513d89ce44f2a2ac5a10b3a234a968c3d103fe06cc0f28750952f51549688a97153a49dc4c852d1a5a22a52a2ac2c105762c12a07c2d3281d50462128f1ea7e7114ca0583f50e6219ac9df4d8b837e362a658c3991961128e03085d707a2128c3a892798d164a8a251c3d101e20d5447a41e5874e372c0b192a30de250bc01b851c813749e412a82591aa10186030809b09460792946c2070cc5383634691428947131410393a322dd126e10a866283cb07943a7939900c20e9404d80cd0bae0f447f2941103ea170c94684a30d761af424d93d9040e49cc948805505220df41c193f31c1a381c9eac55715b5383676c8e0d28614a360f281f507a201841d2874f079e4a3407780e904e234b400482131e764f548289100a51b0794a088061079e5154a2b86c30ce61a1c0038ff100ae4a32a2bc3a50d6e450aa2ad41103ca07d494885d70e9e170c03083d1079e4e6404d80cd28aa15b4a2f86c30ce61a1c003928d00aa081ca2b528d874a408479d928ca8bf0e9435b829107060e149fc5455874a015c004902124e6081c79d82150d6e1bd4a16cf05284b2be477f54218ed62ceaa08c1ef03c9501601b840285d30d241e382e8a7b303a4696917c83cb01842eb87510d161c341d2809b03ca07fc0de81550b821d2c0ea82ed01724f642b681b3033a44ac143905b0712426491f83c70e0a50b29ecc0610bae07940ff8155074a1d442e081d50172026c345874b0dde4f640db93bb040e49cc3ae86c30946126ca15812b2131450e02b927283cb01842eb87510d16026ca029143034e15b489581e30d7a08543ae820d03c950162eb81e71db64f662eb80610ea21a2c04d93d922854fb61c781caa7b30d549d1c2150eb94e5e2ce859b17f928662ce859b170123769cb88dd058a504246eca1911b93fa631586949e3346dc2484b3b92ca12cc4ad477f84de1b0c10d824480c3026c2eb806116761dfc3a8839f03de13141aa83cf03ea3e5410693d91e321b0c33980069e3313149ec86c31fd209ba59dcb3b0e9e175c0308f1906aa026c10681ff03c607849ee8edb24f615b4895c4eb22554a1646382b5119126f64de89ab057a26924dec2c3056e26f278cc3a902aa17040ea820d20a52cee03083550136175c3a881ef167612c435d86bd04de400c82d83550bae1d441378055041a414c004820f073e07bc80183cf03ea4a1479d8f1926f2467c9d192370efa155c59853a38c1e08cc9e782b7289d467e8cf809f246e155c596519fa7da0284a274f198bc2202c3c78f811e3248dca124b3b80c20d542eb875128a2026c06681f5250a2cec8cf86b72126150c60d8efea50b290446d8965123634043c787971016211c2f088050966501259dc5d70ea207d40f7939906aa3f948cf8543183639c49bc923727461724a1085df02ce202c0db8f81025e4a1459d5379a7324de2738d3ed1ce2513e2ab89ac9ce302846ee8e711cca19d421189faa7db155c4fa53cf8aae26fa8cfcfe50ed61784405878f1f023c6491b8b3b013e49dc7328b3107ba2d0a78cc5d70ea207d460fc9b7152b281c4028a168ed712e425b8c1e80c3175c04d80610efe1d441a9839f03de07d49ff8f951e3219cc35b919f27262a549e7939b28b61dac2ab8ad8a79f518ca278e06a33f175c04d80610efe1d441a9839f03ea3e5478c8673000e1adc0f783cf233e23144cc85e110161e3c4d19237153d467e7038fe9a0063cec328924e952b041c4cc81091bc2095c6ed499989722b644cc876b15293c66262919e8eff1314a2a406181363fa435e84b1019a175ca2f874f00c24fb2085d1fb22c2469a030c3a902aa079c2e081d5012a01849cf93a90aa651842c588ec80c30184a308f1880c31784407877f0216018456893cf0586166c54c4061858a0b040308b1ea8c316742cd895ca8bf03342eb875127320e7c1a981ef03ea517ca308a4128c651969cd945b243a4de63c787971016211c9bc54638a86033416093a32842059c9ea81b6948329049ce8553108a23544ae87651a0151869cc85e110161e3c7c08cc128c2268c90e8b3b24ee2a72a30c2c1136e) (ReplayFast.packedGroup 6 0x430c22983a702aa075472086c296870ba40c680610bae1af435886b7218638d494d81ff0e9e2d0c22c8531006a512a5a1d3ff21863f940638f072726306c9bc8e71233e1df490e81c71cca13d45a1529b8d621af486186b703ea05543a881b700b619f42e88ffa9c6b1ac403086bd0c86430c35b82e90832101c32e84370cc2343c71a91451fe24a6a9d4c5c90f1a1e3c7be880b25a3077c08085dea537031c1f5d44d07d6241a71ac3a702aa38d2335d40b0cd64a6a92dc51b0a321bcc8acc0370801392e8ac8df50206392a883cd31082d39062458e409e0f440ca268b3b12363d041428e6c9d2711846984d0f86fa0b4c92d42e987a2343c35386ad031a175c3a883a903fe17040aa81d522a20ba2687c3d100c20d546874e178d124eba687c34928c1128e13d8670831b06347498d0f0bae128c34f86a3034e2b8c91f92d095c70e9417f82151e0d128e356869f0d460f443a88e55247e15f410a8d570692436483c418d9d261ac457180610d4e1a8c6878207031a381c25181ef1c2d247e48f924d021237d270bc69f0d461ad435886ad0bae1d44946923f28492b8e2518e931a1e1a9c35880610bae0f443a892792752081ca3344a39d26343c1d286b50d6217540df80610bae114c25284a315c60fcc6ab872f05a61bac8834ae39d261ac42eb86ad0d461a7c35a845303de1d4472a85bd2375128e1e887511c2e128a56bcae315aa151456b4ae38aa2152c571513795b615445744ee9807a0ffa76dc60f04ea4a02749c0611a1e175c7498edb03de17540d9921f0e1a1d4493c868b28d215b436193f10e7e44da76dcd0f0bae3b6c0f78ee8a49b247c7504ee980c2175468785d70ea251a4749820726562094155924d05563ba2a34c68b0d7a190c257857f08be3952a33d24d1dd3382c4838ab3057a2b42705cee91c66093470553878d86190c91f4e9380c2175468785d709961024257857f08be07bc3a8868b1ca9343e2eb8d0f1d261ab49c34e9383de01842ea921f1d26343c2eb875125461bc42dc86bb095e16340ae945f9fca147aa2bc603082d456607c80fd1bbd3a4e68780610bae07bc70bc4cb0baa1d4495186f10b721ab4257858d02ba146c21a851e9a1f01842eb8d0f1c2e06cca2f4e1783de175c0308d0f28ae1ab42ea86bb095e16343a8873d1c2e194402e91592482433c83c4e179c2e175c0308d0f28ae1adc1378e92a8c34b5c47a54578d5a175435d921f0d6e515c8dd845328bf07bc3a8873d226d515e2ea86bb0d5a487c35b91bb0366114aa28c399039151061d4874aa85f0adc5955427857a454e1618b04a26f069c0ce913722a5507e54e82c312094f6615f82c512354cae1e1932a831b471c12083c3031a454a783c2d31aad2a5690e8a949a1f3c1c70b8d0f0d7a083413786b5099601849d48c7b078a490c88753a99f96315c6664f0783de343c35e84cb1c2e175c749856d22e623d2749c06103ce23d41e280cb1d264e7c9d489669d273c144838e5b247a2a4c91989969cb70b0c54f4e35a5be0752687ce1700c2175c71a8d0f0d621a9c351869f04de083c0f78751247e39542be805d2082456487890789c6b07bc68786a711e9343e2ea8061095e1b0c2bf845f03de4f621f5c3eb04aa38d470e8ddf1a1e37d21f5ce931dea396c1f58f06a7b3190c2eb93bb9caa1d42946c69f0d4648962de8e549c2f0f441aa903311e92b7e00c8013018919f635e84af08be190c72a44a3874a46ec17a92b680c7018c3a840ed8b821d2a030c4ad00c1018e2e08e1680c3018403180ed098a1aec25193d924f2175ca0f45059fca1472268c035209903b6030806324f2175c3a884a304e208541df82a901da1164346916f255219141f6928c81db018407685d700c649e43a884a3077e134410a93d90cfa19cc003815d04e20aa4282850b8abe15a4666450584260e94a2b84010a3a4a641768f8c89a309c41548215074a06f40f18f3b051e1b0c32292808947018c2eb806124f21d4425185050d6e081c33980070d0e19f434680ed019a0f3c268850b0a8606742908e07021701540854521940a50c2285c15d040e50241d293bb28ae03cc200851d2532142a268c06101da13440f1450580c60e94076914280c7128403141458b3e167456f406381da128c03080cd0bae148436180630a0a07fc1cf874f079e05740a28543033a15a42af945f244a0df466682a8a44b16dc17f850d1f2a44720a2c15d01d203bc3618673000e06dc91284590b6e1a1433d8145284e0b44935542785fe1bac3078651082209bc956c1e50321051616781451092336424752258ce6001c10d92251b9608348285225a06e4af434a45058d86078ca0f868928a1018e2eb80610a421b0c339800701da128c066942703fe4ab41cf874f079e0574031942f0a8606742af945f08b216dc24785050a1a0bfc1c082cf087a171491294610bc220244058f7d0f1e3e04a2094638b3e168450b5225a44a167c2d088d8a8c312e4a3085dd16fe202c15b81070f1e26dc3be8b30a8c3167c2d089faa8bf086c95a82cf064a0bfc3758706a85f0574a0493690d8619cc00381b7277603cc0468f3b285e493c93592cb0ca209ba935c381059e49aaa17c15d277603cc04686c30ce6001c0319409206a4a6428e82ed0711018e0ae8569036e502c20387310cd641140315427a812)) (q (ReplayFast.packedGroup 6 0x117c230845927ed0bf603085d7031a01640d981a72186079436183f1073e19cc00383cf03ea1d3c0ce8543081215a42c382fd0935161e64d88251b9612769c4832489374ffc70382ab24fe23141f9ca2b153e1724919944301a6264a1f8c1ff074e402a0f2c05900c2110483b86430d7a456c86186b70a8606342eb81b3034e18946878663025a07941cf874f079e07d417f820d0dba081c130927f05d215b47fd850d0f76451495a8735068703f407c81011bb90ba66988413203d079635e844121861adc3a8867d254617442b6406380c61d420a6c5890b2612ba031c6bd0d62430c32186b728d2161c72a405980c61314265805903ca3f94109821505d21ad4030904f079e1af410383a51936381c0a6815d0a0a1bac94c81b705da3b6c02d926508220e24143937d15bd053603186bd03ca1ad4030805905d2413c1038c9b1c0e126424e84c50686084c10a874f140a175c1e783a5099612c42e1814d025e05241f88ad70826104400d904707e64a021f8c5e115be202c04a878f07d7071c4d1414d836e016c9f7814c868707d4174c18d0bae07940ff8155036e018c43f80590932127435d83a50ea21c34a1592790b823fac095920c83cb018c35d818d0bae0f440ff82e90ea1018e0f2806307a20f3c1a183eb00b20e94356869f0d461a9c10380611936381c4b383f1093605640ae814915ae104c823801b01620a4224dc3a50d3e1a8c0db8ae30426016c12182ed22564af4823801b0c1e0fce0e18f3a87e32be410a8eb30c1e1b3c77f43eb80b20e941a1869f0d461a9c0f2806307a2081c1e7806108a6101c20584a9094a326c70383eb07da0fc41f7860f0e5e0b4c9328389208e13b42cb84891fe22b7a1f5c69f0d4608548dd860f02ba1bac571434383ca016403183d1040e0f3c03086c3209e326c3398e07000e25bc1d2840905fb47741448f3a80c7079402c83a5031a01842eb81ff02aa0bf434f86a30d5a018a17ec3a521861b0c14781d485d31704120c2f52881079602c864303ca081c24d41e58bae016403086b12186190c0f283cf07a20e9435b915b0832101c205865d086e19844fb8edb1e7609048a2940304e634b47f883ea84fb04240838dd6848309cc10982871ea235fa0f2c6b70d62085476d860d27750166174818d00c2090402c84c509961aec35e92a302ba06dc2eb8751073e07d41e780c7068644ac0c3818903ca09bc1068fcb259e006a0f2c8250fd1016612085d700c20634174827d0d5a4a8c35186a70d6205740db8751073e0164121912b030e06241228e0704de12948678eb315f216dc0b9849324d6212202cc15d036e114c203840b07e60fd40f2826f1aae1bac02c41e583ca4b2c167819084fb05740db90c322b6016c28d85190de21bcc3758751073e07d41e7827d05fa0bac1a1d0cf00b633341378ff925590bf67fd82eb8ba24b0213ec3ed086e0fd406386c30cd6002400c93f28487016c20b424184861a8c35386b50d5a2d0c174818d00c2175c17581ff07920e7c3a783cf04fa0bf40b9834308263c648a88f3b1aae083c1208e0712df4f544b3ce07123e241a3f4ce0727aa2b7a1a1c6ad0d6a05cc35186a705d201841a191511e761eec6ab820f0482381c56b8907153e368c92647bb802a003c0604343999a3ad217ed3ff1fca031c1a187bb036e04bc17e8a41183639c49bc919f038d1eee2eb85c3018e061c0c48f07048a381c137945c86873fc417ec5d70b86031c783427d85d21a7c35386b50d5a0634030841908a6101c20591bb08ca0fc40b983ef1aae0b4c79d915104fa00643dd8ff105ba3c14a26908904de0bf47e58301068612ec77f47bb85ba06dc10e93890322091c1808ff1289a0d0c25d8eb286871fa43f587bb0eea0d0c0358e1485d71ab40fa87510b82510437786e91aad090e174896712de131435d84b11686063403085d7133207fca1d839f0e9e0f3c8ce8243025e05640a482eb14824de48cf81c7289e0b0415b92dd279e09bc725c23123150bae09782eb2165090e063943b036e44ac0c3818920ea1b747258a4126f24ef4121820d04de006c967824484874b741218e06a5bb4b749cd4e4b818e392a83ac0c7001250ec17f837d070247dc9df820d20ea381c56f946514814b7690e945aa33b467436e80c71fe2392e72587358e6a236a94dd3e90bbd4676a1d80c71d6a016409782eb1fe242ce0638e4b0bc2236c4058ca50f1e24644b180a5038d01660db82ff00b20b3c85950899e0a2b7a83ac1b705fe01641be82cf0c9608f275ace0704de2b5c56fce4b120d26662eb81bd074e07d40aa870d0ea206dc2e0944103aa1bbc37492dd15be26647f5819093330e9c0de919d041a09bc062831b01123ad24b7c96716860ba40c680610bae25bc339907503fe1d3c84480c708b234c46668e0704de2b5c4838999249942268619089223a00f48e65089a1264224698845f1fd142266668e0704de2b5ca165075a2b6430c1d381f502aa06dc0ea90cf0ea21a0c33c873d088a41e41378e358ca2183a4b7cb430d85259e5a182e9031a01842eb84cb0812114c2038e3503fe0e7c3a786c30ce639048dd921f249e1714169896f2112259c83a8eb2a1134ffca2685dd10164a6c4bb496f8dfe3fc49ff944d0bba202440587f5253625bc844896aa5373e0465290270dbe235271ac0610996) (q (ReplayFast.packedGroup 6 0x4d6492042418822174420983a92186456c0908d310a82165422f87091caa3cec8ea914e847f02441aa82fd00b207b42eb875100c207cc3f482e90e1608fc06680e1021e002412086b705de085417a94410afa41e43218eda85df50ec1774241878e175c3a883a90e1a016426986c30e8219e43458dcf1e760e2416892be847f024402c85d705fa1d4426990c3047e1adc12042ef9fe24eda11fc0590bae0bf43a8806103e61fa417484d31f9602441aa81ed0d861a2c70b823f05de2b5c9cf82b9057e4f22177ce0b10fd024602c85d705fa1d4403081f30fd20ba40f684d3118a1adc177865b27624dfc04880cd01c2037c0878245040e08341f9801b0cbb052489543f38e160fcc2ab8c2087e750ec5af8ed914b2290c5224091a186048472a809127f90bbe46286b700b2175c17e875107520bbc031821501c2043c148821306fa09d48858659080e411c307923f0e164cea177c8c505de101c88542ef918a1adc3f4805903e650ec17e81ed0bae1d4403082e9078e0ea438684d307e6196432e88e101c2043c00482ef1a1e419a177c3a90dd21cfc49382d105de318a493cf6f095712ac86890fb09de04a609481b691c304842058d0f13ee506c044838887e73f9447080cd021e47ec9fa939f15ae29f41f9858a91c3430c321907b2881231617e805903da175c3a8806103e61fa41748a970bae1d441d4805909a61b0c39e86830d1619e4a1d906705a646e402c84d30d861a2c70b8fcb1c0e2b5c9c7887f9dd62aca174c3a909a6038c15590c302424b5c32891af0d6e1a243458e17041a3334064801905d11fa602c80610bae0bf43a884d302ba1bc42dc851d0a36139c8ad80e101be3fda11fc23f0ebb16842ce8a06847f08fc9db4647953e0ad455943f385720afc57e84b315f508fe2ab854d184d01862eb82fd0ea2016426983f3047e0182220c4410ad908fe22c8689286e16f429886c3047e188ca02406187e6069c0d980590bae0bf43a883a90e1a134c32385d10aca018436186730e821cf4341800705fe0b4c9fc92c080c315940d3912b082607cc312806101be1d743bfc20d003501862b2812100c234c4331846127f9191e2eb875100b2134c2b6844107521b0c39e82ff05a6102492043f3834e06cc02c81ed03e6150c2eb82fd0ea2134c9518c9d0de215a493c85b90d6e1a241ba837d059e0b4ca2f921122b6490406686511c0e09bc9db85a10b3a266a17ec1f900b108fe22086c2831b17242e38a868123117c044867080c31024208856c80b301842eb805901221a8c35687510d3e170472a409183ea016603086a30d4e1ac435680590a8606342eb82fd251a02442af875127fe104c1a983f3048a381c137877f120d02460c685d703fe018435386ad00b2150c0c6839f0e9e0d4c3238091047d19ae28682fe847f127433588db12ee06e42d0872b073a23cc2ee880910163df43c7852d194a249c3be891b05960eec95d409180b2018432383530e9e0e7c17e86a30d4e1ac42a1818d079e0244103823f1c0e4e443bf409180c21a9c35a86b10d5a01642a1818d02e602449ff8fcb1c0e09bc3bf473581a64e92048c4590d4e16dc954809107ee3cec6ab42fd831a175c17e81fe893b172447942fd80c21a9c35a86b10d5a01640c6874f0e6a157c2b283f306a6150c24e82fc87e7157c1a9839f059e0ef40c48325034e4e2217ec3f3040e471c17e449d86a60e7c2a181a7033a0f3c3f482cf09391fa63f48207238e381c57c85e11016268c2968af48fd3031c1a192b48e6b1d3c03086a70d6a1ac43568059031a0d4c2a187350fd1191e1a9839f077a069c0ce86468fd3281446d897707e623cc29685c920551cd65028353073e150ca1c81a7033a0f3c405878f1f02191c39a8207238e381c3bfca2b1566034ca184735818e0d0c60f4647859e0c9432382fe8cd73dfc335467d9f522012335c8db12ee0e7439c88450fe2316c4b8452d8f1e1df404a83a505220df46524521994a1df41be87948a170b4c37586da87e7515447983f30b9248c224dc3b720510fce48d88db07e334044b242fd9c0e241a0f2c92711c1018602c81a70bae06cc0f282fd040e09bc1068061037a0e9c0fa87510e1a17040ea850b07e21b0c32892e087e3132c808852c80c30bf40f285d7031a01640d9820d04de083c103819d034e01840ff839f0e9e0f3c28583f10d86194402e8773093645741f990c3086a1164927848f229e3cea1f9c6c3040e424c8e9877e87e3132c35d856d2256392c1f891a71f950fc69c4864f1a1d0bf602c818d036607942a1806105fa12c426284cb0bc220244058f7d07e21d3c0fa83f30abe14848278ccd1c0e241c51585c91566161e06991228a433e043c78ccd140a381c4838a95153d0fce1f881f5079e1d3c1cf82fd099613142588059033a069c2eb818d036607942a180610ada170c29083f3042a13149f884110e5e3b6a290c4110b0d0fce50285e110163e043c78e070556241c5159459152a034c54643f180b20bf435d84cb098a175c0c681ff0ea21c3495185c127e215b217ec059033a069c2eb818d036607942a180612186456c361867307e21d3c1e781f505fa126c2af8ccd1c0e0aac93f9391120e28ac2e485dd10163e041f9916f28be148436e80d3204e2ac21f9d39107e5126e0a68673000e430c2b6852d0826) (ReplayFast.packedGroup 6 0x12b46d9863b0362068c6ce8cfb20e2148c292907f1b6d1f466998d511a2e0c141c0837b064210641c282a70fa236cc0a681b1034633ec5b3863b20e2148c83f4b679b3a16242c78db90bea2da42a0854b16cd1f46398872f0b02192424f84f30c1e36246b6862b228a36bc2338b62844f0a5c5ec422584d6097c1338227048e1f443e68d511a6608940cc8d16844b012c1829095044a2f6670e8db2844f1f443e6826704be091c660881b1f8a06645ec863919c2341c113804b22f6425466584ad1ab1089e6848cc31a26089c69087310b260e1c2c485810c9a4d54279862b0c5e343468d8d1f07c612846884d0799c218e46838d09198644246908227860e089c14b84ad1a39341e31c917b20e644246ae4bd98332097c68382671a4a0e041bd83210b12163c6d6864d1a7e06c469785410a4a0c2403f8bd89b5b1cc4397860f0c5e36b26e3c7190e2e35323e8c8190fa2099c12f82471982371a30cc7310e5e13cc3078d6d0c5e17ec6da44f38e621cbc318860e87c71864279846707c5371e135825f1a66099c39883850b260e1c2c4837b0b02163c6e38d6d1c1636dc9aa91090c2218ac317820b1b3a145c6d78db509e642441f1802708ca119c6538d8920fa10fc1538cdb052a2dea705c26b04be099c6a887310e5e0dec1c086ff0646382c307862f0e2a36d270ec295095a336a70bc2970cca435a705cd33060e0e141bd8649055236cc14b807f16c1371e6998d510e620e142c9872f070e16241bd8581070218c421c93550c1e36dc1918649060e0aa46d9829716c133063988593070e16242c087b30c624d5466047b39b8e34943d98d469b8f1cc42c9872f070e16242c08dc726aa183c3248e0b0e3235f2705d0df1baf1c646e64dcf9b7a437c6b84dc78c5618bc41786391b5b1c7c69e482f905e368e38f8dc09aff1c6469f4cc1998234b639187171ab933066608d4d1aba11343888d5a99831c7c6608d0f8e3236a2660c44d0e323742631cd2f19c2335a610c6170c2a35e2038c049049a0a54038404f809e00bc12f8080983f18b44cd4c1b8b6e447c28f40718c7201c25afc33725dd2d0e22c8fee95c7008c30d83e895bf0bd49734ad786fe0de41904a9580762a3601881b694b3007c12590dc8fb3011412580668cef11b401387d90ced29161b5836d219e33341904a438b1a15fc28b4a418b0a17da41bc7bb106d27de1d18744933716bc2ad8f82933316b42ec8fbf1f0d264e1678349235520ce41991f082830b4c0a0496f8aae17824b3c3a30e9e1d22493c65b0d8523862d088da918b19fc8d4487f8d1e1bb43a547e987164c9a3a0c5c70a9a177239fc5bb1b591aa61a78dc684830e3c1204595869e4c220bcc14b02f112ae07492ce87e71aa48d043838706001c339837105210fae2df923485fb0f0491c42ef80b647e20cac3f5227a006a031c38f00c502d629a824281670ed41d98b6a8153387420e8e3281230e6c39b40618732072a02cc05909a6018435686a7012202a425685d706a61d441a4812103da0f1c14391da8153018425680610d5a175c04883530ea21a9c02c84d3024207cc0f6928d0bae0d4c8a88349078e00d438680c903860b9a048c061095a0654030805909a6175c09081f903e60244358820d0d4e081c8a8820f04de1a7c35186ad0ea21c340548235016a02cc0648ff708b250da059c3a903863954307923f063250d2054c6a71f95024602c84d300c2048404a81ed03e607e40ca869f0d461a9c35886ad0bae1d4438692a31936381c17482ef015202dc059943b012202d417e85dd247e006ca22845308262b5a17ec80b0f1e1a7c351923f15c604bc1f5409187520f1c72a8583042a0a1c04842ef80c20164351869f0bae07e43a883a905de48fc95b42ef80b2134c03086a703da1ac435686a30d3e175c0fc87511936381c17492a303e60654a1d923f288a114c89b82fc85d31724515419580c21a7c35186b100b2175c17782e906aa09bc0ca82cf03f20fca253c36b06490fce3a883a9034e31da177c06100b2134c0d981a703e607e4090869f0d461a9c35886ad0bae1d44174826f040e0834177922501910bbe1d4801505de091217ec5dd10161e3c57089a31a022a7a177c2cf18ed0ba602c80610bae07e43a881b3034e1a7c35186a70d62326c70382e9247e2b8a174ca9f15660ad456842418732330205ac14902f606da048d3bf1e7610543074089802a003c0644063a52e072a030c0610bae0bf43a8805903e61fa405a8091059e0d2403180e101be02240c4865d036e05660ac801a811301642eb82fd0ea201840f987e9016a0244167834900c60384087800907521c3426980890d160a44361821306ee4634190911103264b6a044c0590bae0bf43a8806103e61fa405a8091059e0d2403180e1021e002406f84d301121b0c12093b11ff509061a485d70ea20ea416786250e1a419c374873f094e12aa044c5d70ea20ea439e92b905fe0834841406389a6048401a806301923a4c044406380c61a2c3614089806a430c064808904821adc321905b1ca909061d486c30e7a4ae470b823f999a09ba05ac4d308b21a24a1b85bd0a6202d43618623086e100a048c2fd00b207b42eb875100c207cc3f482e9078e1c34269809103360d5411f85d10826197420884070482043c253800905de469436142ef8e82)))) (q (q (ReplayFast.packedGroup 6 0x84620c8ccd0ca20e141bd838118d235b4215842d1ac235a40d0cfd9016a14cc0d0406b8bfa01ac52c82c904ba098469f862b0c5e082c10887eb0695149602185248fd71fac6c480fd19851fae07a85930b02040c07e87eb091a327c8298cd28fd7186438f84a1199518662508ce686970b2469f8211041618bc32887eb00d6296412e8261048e204c610834b048e0b24130825d14b201ac69f862f0fd6194440980231b6a345c02180670eda3f1430c8ce919f6069c6ce434b9a0a3424021834b21be127c6ac4d058e3e3414840881f21be127c6e44813902630866c48d4b16ab1c7c6c948139f7a2d540118db51b3a204c8484b559a1e356c38e8d4c8fd717f4164825d04c2351c6b68d3f0c5e30822fec2c90c6234fa035c2c900d618bc69f406b94b20b241308b550bfa19442798d3f0c22091c08487eb097601ac23390811d0235b23f5cdc50fd520be01191468bfb34845aa8a59059209741238d810c5635542fe882e9b030b2469fc7310e5e38d2690c2c904c21cc43978daf0ca234825aaca590592097413087310e5e18cc2798b551a7e34846d74d3f8592098412e8a590c6613cc5aa87310e5e340c690c62b0c1d340e6d18d5496ab2d54651cd471ada308638f8d7896ab17e43eac02308ce0f9c3ea87e7021212ea52cc2c904ba098411287310e5e31d463286510c1e18bc38f8c808cd746dc287866a8697008c40d881f1f8a420423a806708ca03d408180fd1932414c66542c99a420b241a587a98f5234bc5c28d3d10461c4469f48238e5e1c323d4c7310b260e1c2c485810e2e34fc9aa862f0f511f462c486310b021cc42c9838726aa34fc5c287111a791ea638e8d3c8bfb04242fe46158e5e4a921a5c22506960b2430a87a599021dee38e8c710e5e1c44642870d8c9a432230acb851a410d2e3e887cd10321ea484082c90c723484123872f0e5a0d2c386877b16aa17be31887310b260e1c2c485810bde18546d393550e2e3742386c70d0ef72e1402285251af21c746b4470d8e5e1cb45aa80db086618c41c283730b02163c8db91a30a360a443d2434b8fa21f3440c87a921020b2431c8d2104d2091c5c2834b007a18c43bd85ef1b72111c41183510e1a3f923bdc0450c2618546818dc10856296421a90b1196517be2f7842b0cad17be3988593070e16242c08d9326aa1c446cb434b9a422e143e887cd10320b241238c2106961dec21584251ac10d2e6908b850fa21ea484080450592091c292872d1af21c446c08d7d0bde43641a587508fa301141648d2104d2091c3e88419085610b42128ca31c1608341a88d8f1c3a42546e34e1d808a38746c7cce1212a363a70ecfe510461c3624f870c9c17338484a8d8f1b72371e24f8d749b73125c6624d8f9b1e12b46694497807a0e141b984969a07184c30a8dc101b6364a651d09519451f46690872f0e5a2d54123804505921f44681881f21021494022824705921f4484a8ce11aea12b46674d039842091c3bd4b858e5e1cb45aa47d1808a0b2431c8d21048e42545c287d11b1e04246dc82f505e6372468186150042208632b88210fb136e602290950c621cc42c983870b1216046dc93551b9936e602290950e5e1cb43888db8970b091c022909509e62e1440f908114b2192431891b5195d2e161238b85059136e69b08dc8970b3324022909509e6192406d8dbc96ab0bd49b047a585e63312164cdc71a4209a41128c751a660114123844f1b1204245aa82c9095a36ca164c72d0c760a5c84a82c90f4a0f243f384bd0bae1d446dc4b559a4209a4123822518ea34cc6e3844f1b121cc41c2872f06f6160439682a719b6053414a864909e6183c6b6862b0c5e083c6d791451b6a119c5c286e116a9113e022849f094236cc66d863b212a03f43d4844f210243ba6e3cd2104d2089463a8d33008a091c6e38d6d0046107c6c4849f1b6642543d4908109423b4466d4dc79a4209a4699822518ea091c6ae8dad86aa331224bc49710460a426aec27f09e618c402286491b66357465391b51b1204246274d5d89e619246d9827f008a040c6274d21844a347c1374bcd8832433a5cccb99179a0ccc5d04d1f8c4a344e398872f263934463988593070e16242c093551af9343e391871f1b4d343600f8021191d3306318872f0e5a330203bc03d00ed341e39687111b8e356c28693bc99eb19ac8db4cc38942336a660c50d0de92f6632484f317b1328e6b48da50fa31924279470f893e31f2292c425210901a602287310e5e13cc307862f00d21f4438785330a491f4638f8dd08a4b1cbc2c4858f0e121502034c5250e5e36dc6b68db50e1e008c03485330eda36747e28ce88a4b1cbc2928db71ada1c3c21185331b391496397842d084a35f46b485330e1d0896397837b0702097c133819906424a9411242278fa235a420e8d84844b097c1c0837b04ce06641908227044a1064135802f048e0e142c4858f00a206c42a09043055214940a68113034604b400d80871d66109c6978d4d1b5236946518307052e041c48e47d18842109c6b04525883201442c4858f0a82105c3018633070a164c1c084a1034604b400d809323461f442108d7d1a1a34a46a38cf50a4a41c25ecc49f1ac12d9e24f8da48e1b136438686c08fa3343c6a6422784d6097c699822504ce091c0cc82271a66354468b84190fa2) (ReplayFast.packedGroup 6 0x1ac1bd83811ab2096c0888fbd03420c8468e8d3b15860c2403441118c9a375a06dc0010a1a1cc439780db0c66183c31784151a9a1c7c1a540db8ca6017c04d80270c2602d47d9865300be026c0138613016a195c40f908116ce02d40118ce90f9e036c3048ed10c3201ac3178f730a49036e0358d471a9a356c3e78f7319e100fe035811e80031434013867300d600040178051087e465408a80db0592515c10e40018a1a18d40138613016a01ac1c2837b000231a412c865710321f3401f86011a5100fe14b8312800314340138613016a01ac33b81310222314456f8c8100023f1440d90df058e1c441778c84800302d403585fb18b2089c01f90910e220004642883121ca318201fcc71087600fa088c0b50c2619dc34b867300d6008c12c90df1036207c7e2908115c613c42fe8adf0222133407e8619016a008c23a84650e3a17ec14d84a1197d0a6e05a806b0e5a0bcc14d843b07ca335a2fec0b500d60e141b9829119f232cc2fd8c8f05e63d9a098c50d004e02d430986770ca601ac04d90df103220a409885fd05260a5c64d8c948bfb18d48628026826302d4329809b21be2064414850d0c6a009c332806b02621a64149829719363182098c06b016a143401390df00461a5c40f90810222133407e8819105218d433281308a4b34fc6774131870a0dec34c84a11fb20a5c09844cd899623f2088c38506f603d408887d900ce0ab402081319936331a091c7d30fb1009e05a806b0e621cbc68f81311ada36bc222862b194e34fc30780271a6618cc3248db3052e11f463a802f00a210fc8ca8123043d11f61258103008a463a098c49f00d60e141bd81310c020b1e035824d04b2318408fc43f023e4652098c5fd026202d403582c71b7a111478b8535195e31f426a84db020623f2163c0b500d6437c40d881f1f8a4204266847d0046009c63c82c7195511f626680b500d611f410e86030c5e37048488da108763ef401f85251a3511f605a802f006a31e423e8caa899b02d403591f30a6a007426645fd9ae218ac108c2111a2104c605a87310b260e1c2c485810bfa373c86f862b1a7e4d543d98dcd170a04c22fec8190f9a17f46de862b1a7e34ec67084a119c517f640c87cd0bfa193e035838506f618067ec8c9a8bfb01ac1c2837306f60aa42fe86bb052234dc1638297062631e22fec0b500d6350c14b8313154e10fc644450d9a3e36242868d1f1b121cc42c983870b1216043179355170a365c38c8d4a8a6b1cc43968fe88a1b364c388871d1b2e208c6c24497842235f2246c6df15b1105638e87231ab50d2e6d382178c5e085a177c72f0c9e0c54384429b95b22b543728ab6844f00e434e421780d61cbc3968f7325321bd206dc38506e6036a08dc06b0b26160424784450919036e08d8290816b106410b80db00d646542698419016a085c06d82b1053606c4113429b8832085c06d806b232a0e141b9829a856301ac8ca8d1f070a0dcc6b6829b99b244ec7f24217816a347c10b8d6d044b347c3188d3f1a6601ac66c824b1ab9085e05a842b085a01ac10b8cd909e6089438c87111a0e2e146c984971b4d08962c485810e62164c1c3863126aa01ac66c8da9092e365a10bc72f1ad208443868d7c84231c643888d47170a35e20dac7310b260e1c2c485811aea18c48db93550a1a3734098c7111b91036e05a8c690c6216242c087310b260e1c9aa8c850832347c63a813101b631b2098c419236e109c638850d0e22320206dc06b19b218c41c2837301b6468c14840b58e621cbc05a860f082a1cbc39880b50c1e192469f8211083a1084212841900d60e141bd813118da318463e84a10562315414d824d1565067e63e8c61070a0dec154824d044904c639787310c1e192469f806b070a0e042c7802f232a087413f8131033e06ac096801b23aa478a098c0f51b0a369408a8cd71a5e09340248c4e816b084420e8421084a0f6c20c862f007e31b41138d93036a1c7c6a5403f8c5e18ac30b83d5094202d401f805b00ba014462e8c6118e231e46408c550c72127c63e8665053604c44118c8482630804366830b0c021eac11640b58c061284317862b0c2e0f541ed859306e616042c78417093e0bbc0178039006a085c6388c791902315463e8c590a3e07546288495016a14cc31a866509f211b40428c5d190a27fc5da88ab008e1b34098860085df180c20b84a10c5e18ac1648c71190214cc3888c84859301ac1c2859306e60b1c04982910036197410c42119a3e1064035821118ea4654164862b0c5e36d42698daf07b6164c1b9837b0b020e046c4848d0836119c6ce819f035606d48848d17064a33ec95e8d511b6e0c2416f8b9a859301ac68f821118ea1064028802f232a34fc10f8d330246362420d81b11b39048e10082dd07aa0e142c983810b1e045408d8cdb194e024c024801b143e048c0968cfb135e067c27a8d9c8423108c20f8d891b3a06cc1084225852e2a8a108c41900d60e141bd83811aa208445e6805b1f7a14d46db90430ca20bbc2508db31a660ac466d824f060e0a6c55142119aa201ac1bd83811a2e06846998321049e0c1456441a1904a49b4666406b870a0dec1c082250592098412e806b0832194466684f304220d2c63a841f084636240d08d9c869710646668651070a0dec1c084250842107463881a118d9)) (q (ReplayFast.packedGroup 6 0xe3c2d093a903951336271855b0a2d12ee14880871fbd014e1e082711f223c0c0e18383006a006c0299304892f02aca0b448d8c5620aa240ccf7001111a623484811cda119c733448188d611b478f44699e8239e42348f2a88ff0d243d3447d871e2d7a23ac7ef0fc1113e37f8b08868b0ef41a291a6889b1b7c048444ba592202a224c54d2465111e2cf8443900215348b6443f8dc2266221dc0e305550a6e1cf829a882b105421d8f6d0e2a3c5221dc7110e3e3c7220acf1b1eea1c647b543e7812a04821f2d2191e710a161cc828503950f8e2ed83858fc6203a1b9c7f707950d8e7be8d7686971a248f443359faa176a191c5a70dc63e5a18ac3ad0d161d12189d2f10fe613fa183c4db286d0bd619e86e1072220047d7884706c636ea179c15720310bbe2dc82df8e9e1a2c8ff42c98e9e200a163cf8924c50ac61d781d485370d148b24225873e089213fc2cd06661c0418742278c7a08b2112c2cf068a0bfa10ec2cf068a0ef419042179f821782108c80b1f0233ca0dac4b70bbd06b6135821e835707c407941a1877e40c20cfc3bf1f5905362d985cd0bed04c60cc8ec682470924770411f91ee211208dc5c907724a6a08ac67d1a0104461a4925681b7026c93b40b5840608141b4409b813e3fd2038c6df133101ae1ce878f1f02484c3be406988d2119c3b74067812a1dba020c02b1fcd00fe3788992804f14648e4851a803f19348454003807a00043b990868003007c00180271b0a0004279806b066a01046a582f51b261c74389803e80831c6c391803f9b2e19046c4402780d6000466c8027000210cc7f24027870a0dcc240847f0521007e0358001066a0dcc1c081b3003e111c335401f804e000c00f8d88804f06cc0358001066a0dcc1c0844b0f7a33d200fc1b30006352c5aa8cc10001000e000806b066a0dcc1c08003007e007c226850f1a81007e00084f30c9a007a011c39d1f3632ea00fc01f004634b40138da1008236943568daa804700fc00180010c6201ac2c0858f202a008a020c697000612c4035800108724654089814c807f0004318902d0005007e001800107b610e41584003800200fc11280010c6234fc00f87d1000213cc324806b066a00fc3188259021216242c087310b260e1c9aa801f05ea009c258863319b209fc1ed80b5008a000c0339081103e17bc21a8c4f036900fe0358001066a007c17a8c811a3e1dec63a401f800213cc318806b0e62164c1c3858906f616041c0801f18ca347c69f93550c9231d46308323190a0c1c0cf401f800213cc3288001044a0424013806b0ca6026c02084450ca6042400084f30c6601ac66c827f0c6202d43988593070e16242c093550c9200fc00f80691ab2044469240699afe011438c8c4f1b990106035800119b209fc2798d370c9201146278dbc8007194c000863100d6008400f8445000633fc38c82271aa9007e000863100d6007c6868227007d009e3398026807f329c65b87191931009e258800109e6347c32486c28047089c28d4001804634fc30880271a3e00fc00080b500821f546b64041804e00fc00080b5008220bc3ed877504b23b0a020c0231a7e18bc68f8ca3004601ac4128315092d008e0138d1f007e000405a80230c2601046948071008a333c41884ad1ae901060008027016a00fc68f8023105e3f1440d8cc904b21ea43d940239ada34cc011861b08ce042409183e6804f347c01f8001016a036c6b88daf0046185c0138d3704a618e40848820804f036c3978731004e36f4324860f0c5e370401f8d710046347c6d78001016a01ac224806919be042402080670eda3f1467485fb1b4233fc0d68d02804f036c68f802681b7036c68f803f000212c408d80b500d61cbc222862b0a6a477469f8649022a11a46538caf192a185c64641158c56347c1088d6c82230a5c23e40db800212c408d806b15c201a668f803f000212c408d872f04b2092c6d78d330a6a19448ee403f9a3e0004035803f00d2036c63c8c69088a18ac08a8c511a7e18d40888c60822b000403587310e5e11143158d3f0c1e18cc3248caf1a7604461268d2281b706c400084b102361cbc10b80db0e3a1c5c6e08dd10a6a19348ee40db8e62164c1c385890b0236846d3862b0e224d546d44069807e0004258811b016a01ac39883850e5e0dec6d78d6d18ea11143158ca71a7e183c2348d330c92041c6d982a9052e2de403e8922807f000405a87310e5e00fc03480db1ada36cc324860f0c5e36d40d88d9d07c61f5c3c28199034606bc68b8cfb1aa20b7c85e40db81b606c46b481af0e46351a06dc0db000219cc25886c300d6403206dc00108ce19cc258811b016a01ac398872f0d861924307862f01b634f4088871d1a5d044669e85810b1e110c0d58cef0a3e449206dc24d0c72119c3098ad30cae110c40d8819103a3f143e687e7095a318c1f184bb0202339a034c03f0e621cbc63a8c7d0c92183c31787a4807f19cc013c697000212c436140018a1a00040138d1f007e31d2013cd1f0002143405a806b070a0dec0138601089e34ca013cd1f0496193c69940018002009c5ec8d74804f00042868027007e1c3a013c0010a1a009c05a806b00d22e1424f8dc90e5a036c69d825319921c7440d8da51f8a10ec2468ae281b7209418a87111b9901a6000850d01b6127c21d8653016a) (q (ReplayFast.packedGroup 6 0x22f42a788c110c610bc45e479f8b9e314c2b385cf18a6158c644879f0b9e314c65f81d7036206cc66f903d01de105c7fd864d277a105266fc0f508b2130c2d885cf19be3f848a283e50d5617fa66fc0f50986337c2018037281209f266fc6070c06188c3168707082910be2d6842e99b7116413684e30386070420987ff9fa6006c1fc85188f3f116426c85b10d121d3498c94370e8600dc7c2442f83720e4439583d507b20f5c1db85cb0f3e1ffc3fe875b0fba1e343cd842f0efa03dc0ef4cd788021332669c74d0bed140e2818c89115232fc25a809a999f0ffc1fe800f28ad332e0dd83d907ae16a49048cc6997f07ec42f466b8b6619aa1fac3f5248d0c4e3718312991332fc3f1c1f110d9019e1f68c890dba35bc521867300ce4072239c7e308e5332636e87390ce635ba04dc3d507ae46642d5809a8bc7178c80d4cbf997e16cc2b5866b8e9a19aa663c39124c532fe4608cbf03ee07ec65983b70e5606ec1ec83d710be218c2d687fd0eb61e343cd93ed01f2077a65fc5cb197d330e1c8872b03760f641eb87fd0f8a20ec931872123e11e7e0dd83d907ae15e43cf879703be03ec0e54cc180fa06da65fc407117932de22e8fd2996707f445247f987aa0f642d2c6df0b4a40bc3d8452987b205bc29487f90f3e35da295c701077205bc2954caf90c607cc42f450383ee218a280c5010ae2140a173c28705cd32b636e8090995707644a84ca783c60a1c9664ca383b225ca64fc4452545093e78a8e3f049e3bba64cc36d05aa33b47d04c39a78230e264acc45189a28549968bc890ff11641d7887f02c206f42dc872d0b2e2c24695871f09ce183c84c8d65237d32467e08830991f0f5c1ec875a8e7f0fb42b481570e7e318c2728c8d8812493a644c5b71dce3e1c097884524ba4482642c0571ff532062e48a8298fb17842ef85c918f3154c5414c758d1a1eda638c3751f4531a631386690c1d3196025909c98c71f4c2c692d298c316f499243e59e720f947a784251c6131762cf916d19e525be25c896e98b3336401c851c87f741941fd926498ab08c407782aa98a330f42898a1694e7261488c8a72989f1b1c33386c898430c6c18b838897b3049402387528eb3011c0428758979b0b549004b8580ba2b4a5b3c22b19992d5601e84371ff646cc11591b6961313945a140ed875e03b2571c6210c3e1d0a18cc28b050e0c6234cc3c104e20a9c11c872d075a1a648ea81c126051a661d6872d078209c41c190010d31287e19e8372920b241450f81f3120d0c361c5830c95b30f048f347d38b6e1f4a144c00105111f3e3a687ce8f53157c3d446338b7218ca3bdc3b90ef506b600081ac864704ec1914ad5837e4882569c0012319156e2d7855a899b16bc266403f875200fa43fc5bd10fd2b0e3109060835318940d446818d02370a188c3c106210c36197830c956f0e9c96f4aa79aae3b6a551c3751b9529be16992b285cf000417346db85ae1b6a52cc72d26b9293e2e8903c943f1674570859b15d22414179814512ce396c56849058b42268a0a2c59f143e24142cd8ae7028a16844d081f502ae2b3c80c82c31539287e2cf85a103e626823dcc2710f710dce1b985dc935f0b540bd905893331cb49a9493f865a36ea47ec5ab00c52316069858a915701640ec4833834a4f32418c3950a2520be2a292229057152c62d4829812a3f823ecc6dd0fb1208e8fe85f6904313841894343868e0d0a40fc3911b7e1cda40ec76716bd206e2cf82c787220cf416388009027167c9e588119f7e1d023fbd2ab07951dee0b7877a8fd70e3c3f047e78aa618423f0c5c90b420f2c03187c50f9602547be87f103be177c06684b10241156e2e6855b0bed1f6e2cf85dc8fb304bc4cd47d5880e13ba158c5c105611f4e26a8dd28fa300045a147cf8b66314c26c868923a11ef6267893e8f670cbc9b147a98de245da1a1c22f1ff109f61a1827d1be6040c72447a78f520e0c1df82710f4d01c62a980708f531ea41df8271073e3cec0008f03042a34ac01a88108f5300047c883bf1f1a09c410382130f524144074864a8f5720940cf47a9873e09c41df917d0c563cec695904f00aa067a3d3ccf700ae017415340eb81d60ab23d2c015001e030a3bdc54925291dd665681dc8edf0b3c1a482fe8e6316ac04f80628aef11bc2bb84fc8e3f09e44624711898e440a0a3c5c1028e0752387c54b097217822d1c55507ba168c281470d8b8e1842372c5c90b0d05861d785c102c248a2366c459075e17043498f9f017e36546488fb88d3b1a4c6c644ffa1fa13fa246c27109191a661388fd1091b0a9c2468fa08d2f09c405680e923ed19f60b386779efa3de2335c4c9127d19963c78f811f163e4c39b464f87521d1a31ec6e1067a20ca189c5a702760c4a144c289051a0e2231ac6410dae183a319c6f1258e4a8a30cccd925b1185e3338d528c23166c2ee46099f1626bc3be46018b5a018c01180950ce61dda2fec5c927d2176a157c03505160bec15745fb806e3904202862d0e9517be01880510872105c816822b080106b601c918c835300bc0d6406d80da06a22c9c03107fd08f68b083250479160639785810e5a163c37b86f90c5a14622c4c6f920be146229acc2b13fa2ecc9968c228a4b29cc4c28a4f265a29ba28bc4ad0d85143e2a78c488a1b180c38344f3876e) (ReplayFast.packedGroup 6 0xf663e2880910760f2c3ed872127950f5e2e086931f3e116436680bf2032145424a421984323dc462c436787460d821b2c5ad0f1a20ec1428cba86c31d3c1a992ea85371d3c14d435f8f9612cc47b41b9812a018a06dc4e90c1d026e1b08579114a026c3e184fc81370d840df83e301b61cb42dc809b11660d9c45e85d309c6165c22d81b90a86155c454906d1cba193480d41b988e6036c1b28579114a0e3c1f185a103720f641eb916306be17721b3c47301b60d942bc88a5071e0f8c2d081b907b20f5c2a6874122c60d7e1af881506ce0cdc2934473813622cc06d872d06c206fc115879281370f8c2398793013612cc294409b86ca15e4452836101361efa239c0db0af222941b283e30b4211cc951888b067a0d7c2a685570a5222f206dc8c10aba22cc06d885f03da0d822aec8c106c206fc2ed855c8f8745cc0f68885057a217a3dfc1ed10bd0d861b0886c8f3f20543b3847c8af30d843cf455d917a1e4c1b283e30b4206e41ec83d70e5615348b1448d8aba130403340db86ca0f8c2d084b701b50f5603d812086c30d841f185c906ca16840dc83d907ae2304395839d0f8615e43df8c8f102204bc3cb88451016150c0e58f870e72177c04a92130dba20fc33984b11166472c45b4361891a0f542af83d5091a0d941f185a10ffa20441b085c90bba202c3c781c9025e072c40a876706ce20b427185b90a361bc4445932710a622923fec48d0ffa0f8a294c40711510f561b283e30b42215c1ea83610a51215e1b283e30b420d9c294c52910210f56294836507c616842e485dd10161e3c0e4812f039620b442983e306ca16842ee88150ece202c3f683d507b2229445b887f09f6222c36e83a90ede11f4449485383f203e442f452990a60f8a246c48d0a5213f61f18889114a13f445e452987c6172424683650b42222440883672446059c2ee88090fea0f6445e852926f61bfc45b889310fe0d14445448d87c617241b285a1091a225444f838f076e21641e5806306be1f143e585571efa1fc445381df0bbe03ec42b807d0fc1225624683e30b92153429483650b4220441b383610e822054293c7670a4d21e62b48cc08a4f229444993270a4d12361f185c9117a15342948893091a149e01f888a891b0d941ca83e3069a2254246854d117912361de83a307c617241b285a11022177491983671012202c43c882d117a1e3c06680d30a4e072c44282d7012a1234827489583f2217a443c6dd13251e4e1f185c7117911ce1b283e30b420f541eb86730d1621e40528d0108e61e4a440c09526311f0e1b281b907b20f5c3e145278b960f647be87f503ba3d7c293487f86ca0f641894873871e05bc2e5877490e311646cc486b89d241e2434c2cd06664dc2217c55f0b6e336a1b2c42f06ca22fa431c095025e0ac242ac0790b2a01cc00d436586ca218a1c2d2271a610d961c2836510a7154c45b4147875e0ac40a3815300351d6e0c380bb03260ac205dc0af0176006a1c2c75b06ca1ff44298157056202540f381f30a86155c2a688a710ae21a42e48385115a4b4c80c858510e60adc43f8880870b0f541eb859d096e11bc1c285de90a7153445d47fd880e155c454475b8b3e1cac1b283d907ae07cc0fa88550eb606ec2e487fd101221c42ef88530972221c43548718b92167c6614867866e207a42ac1e703ea07cc43388550b921cac2cf81bb191e1e6c1eb83d90ffa2024438888f8b92167c1db92d0911315342a988b4910f1cfc44a48718aa6226a433c55310cd21562a9885490d7214c25b889890cb136c090416389c616ec43586f12546058c0f190b10a3d176e000822a86cb10bc1b288be8a030e2c371850107950d96432859b116e21942ce88b306ca218c2ed8a591181219643181f510ca2292435c5c109c61bc40b1855d0a3521961b2886310ca21ac19683370682224c43882cf03ce07cc0c4886d10be325c9c680d311092196431886510d70d7c2e4875a90cb0cf4445436586ca22f242cc337067a223c01f888690970ecc1b945db8bb60f8a408c3d907ae06ec2e491628bb7176c3adc1e710d9176e2e4875a86cb218c1b283e3885e22fa1b2c811116620440f9885f0b8e0d9425b859d07c6055c2fd83d507b20f5c0d385db1ace358c8ab43e38b3a0f541eb83e305610d964608c8903ea21642e3886506ca212a432c5c719121cac4358899096e0f641eb81e70bb6219440481bb0ff921ae2e383d90fb60d7c404880b0fea3e049bd8715279521660fa88c1085e2164457842f11421cac0f3886b03b2172c665833d11113226217859f0b5222ba1b2c72b06c9212e0f3884a8eb706ec1eb83d90e56167c3ad880b0fb520460fa842f117e229440884fd89fa22da408ccaf05e60b0c43c44fd8b8e0f541ec859b0fce13f41af880b0e2a50021b2c3d907ae06ec8b1435f87b20f5c2ee836510120d841af87fc8ff3167c40888008fc71f8c5a1436587b20f5c1b9836506ce458a3f1c4e7213517ee1d785c10bf60ac401d8263080a18a407647d980a2515c81643e3812a0f8c23744fd87b24dec7e1870c885f10bc659447588de11d427e40db87aa0f5c06d47c39f1616b48a0479f83de21b2280c7c30a01140e7c0878f1f161f647c3442f991222a43f18503116616c43cf85f30e9a00042178cdb116e15543fc88c0885f1e7c3a68cbf03ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73e0e7914d06b6167c2ce89d302c630f21adc1cf229a19740aa835b09c6157c2dd8ca903c6496c056840f00350d6e0e7865d1786079c8a68ba70b92301425b85df10123df43728b77040e202c7c08c0d01723064866835b17792f0e5e181cf17b3081c15e82c515652f0e0e781e7229a2e9c2e48bc318fa177425b855318652f0e0e7865d040e079c5d383b70b9220247be8bbd83be0334353821305562b644124bb78d4e4b5a05cc6970cba055415880b90826006a5d3ca6b16af081c1628a2a967f062423f41cf839e2cfc2cd859f13a6311c60682bd0d3a2e320e7cb3f039d223e15e8b5c907320ec4228f7d0fe2223a0e7c1e716ae172441c8bad181a1f9c404880b1efa3e043728cf316ee073c60c4839a416079c5ab83b70b922edc5d38bc116ba154c41c4bb783ce2d5c2e483b7174e2f043f3880b1f021ec40e78bca974f0e2c19e87e906e61f2c2a987f1186612dc63e4b5796ae31f425b920b14f52d5e5358a5707162a0c40588151f021d9c3d887e916be2a2c1da8a5f16ae292a59fcd1505e62226654906b0c5a101c20041cf8d2e0eac5758035039e23dc15880b90d2e1a9c3458b3f01da42dc27486d318aa22225c1c38b268923de0c388f696e3075445dc0ad11752d5e1d581bd04e20f044458b3f8d1603b431786fa95d71a2c7d049d38b36274a56ac38b143d2ab616a899894e3167c2ce8c3c94b31a2c0764a478aa62992507c59b0b3a29da4e9c59d186523de0be801a917f25dc679893a914b1efc2bc84f307461a2c18a88bf114a3e8456f92ea877b0ef49b348a592e2229445fc8c50af213cc16f85b90f7e22d42c88601074625c498f8207142623dc25b88be91ef2f7c5db8869185922fe45f8c7c918b07bc27947bf8af21d3c2794137824a05dc09b87be917f202c3c78831178922d60fa84f28e872bac1608b4686a30f341a890e689e715e427985b322fe1d3445a8689069622fc3a148c1845e0d3c99f48bf89b205cc2e78531114e22f69579144916b15e4279917f116a031c3a685b312e2173c26785f703624ce245ac1f709e5005e00b841689e713cc62448af88be406a453c459204640fa442d0b90fa6318c3dd8cb68f270ad45a544f392e2304c27988bc8b17154c59f44f38af2162c609897107ae13cc07581fe89e70f5c34485bd0a6211cc04a82bd0f2613cc52340eb9f3e18bc1d686891f4200d413881bf01d60f1485b899918be1b4c695885f8d02183a41cc0d32719162e609858b117a25c22c5c9710b1625c441c8885114e12dc42f48858af21a2c1d6897104e23e843538035209a0ab45098885078222ba453c601114e0af45c18a47013e13ca2c5cc370b3a12dc0f3818d150e177c2c580d3102a03345c8876704e21a9c15683c117d62d7c1c582c5178a081c5774839a45622d2085c2cf06922b5499581810786042c41c48bb8172006a45bd099055922a62ab8a70914f2714462898a913f05dc3dfd06f001918062d0859d140115e662589710af218040fe87be8c0315e40fe857912e222a44538c13058a227c4b88a1315de2214353933d115e180419b8bea915f30dc5f583370e6122a645b8970914f07dc2bc489f83e215e23c9c9ed057a27122bcc9710af21e4c44f8b4703ea283c0ec92ed1785227e4b885790f2607d40f7818d11522d2c25884b70972284c88c92330a8630dc613806710d922660338a708f27312444f8579074225c444c87a703de06343c984b1096e229a44cc57912e22264452caef05762e4244cc1ef1722081c44c489f83ea15e645281ff12e215e43dfc8bd182515e66248971182615e445287b9058a2bbc0c688850b3e1a9c3a88a87040e1efc2ef84b7186d1efe2cf880910163df47c081df27964d6c06688af0ce60aac6548ce50d8115e64b887bf117622944b8889f057a0b145c78a47155a167c2e4920b170612dc2ef880b1f02081c2bc489f914a25c46078b7114ce1b943cd8f7d1f0220246078a670b9225c42cf889f272a177a452c97103ce22dc91588a5117b0b0c5a548a5964a27b408a88a491772c0415e8b24916f304c45ac2bd172122ce1ca81ca836b1b947be88090b9216740da48af8dc21b7c5de48ad8cbe215492948a98b3e07bc0c685df10161e3c5098d6b1695229e61b868d18ea02f4353910d19ca067a3c9c59f0f261b342ef47938b3e262c7e68792914b46145ff489fa29a0bcc44f48a18b3e177c7df8804913f2e9c6798c06913715a403348998b3e2a1c5e292fd0dc914863c78520912b12e4917425ba14648da128c25b04a1224e1cd84948ed317243b486e488630f6c218488b8e5e4002444c12d003522161db8a8689fb13f4201409b81362f623acc09b0eb1182604d860890ff026c70b475781361d5a006c09b00191d4e04d87528eab026c3aa486d8dbe310242fc2bd170521663bb91cd1fc103ae1e281bf0d1a0e94138821522fa3cec00080bd1a563c0c0754857a2b6139c84c48538082031482990be907f0f6c27d48118b4228423feccc90e6d1f0e27980f9020e162a3dfc2c3278d1e4e40089d28d9b3e9c405457990022d5a2aec0a51d0514a68ee8c988a4f170416f44fd802613ba24ad0cd1f7e1f9a239c68b0baa1cb40df8f9f0b7a4c6422c84c5286e408c3169009017a2a9c204840288b71e3c40587e687c70c5434592890dd2355c55386590d7d) (ReplayFast.packedGroup 6 0x32662c4851a9787170c061904b21c118ae26887b684a72f0c559425199320954315424f849e094470c82531dbd33a602a804d04dd33860f7801e8f5712b43d54cdf87a2007a093c1c1024d32be0c7859697871da4515433597860cd45128a1d19e628a25e1caab156233cc55043358b920cd437246d98db238040818e4c974f38e407e8eb08db303f407c8de68c570924704424d9c12093471445918826411a2c7c2491c1d0f0e3158290831f163c36c8388817313a436c914b0c1d02ce21684211c35007e0c780b30172175c00f80b90bae07fc0598bc3031f063c4aa83c3031e164425c840717f5164665780b90b22063c66f43c3995e02e4059818f080e0f0c5d38cdf981a27cc08f8c189997154c6064caf8166101c65747a98b721ea265fccc9213132ce0ae92d492af155c4ad418f816602e42eb818f12ae07fa62bc1b100b1255e32e84130426332a0c7c5d7017207fc0c78bc301650f0e94483150dd21afa0c7c18f0a6602e42eb818f0aca02cc0d9854303fe060c1e18d4f167632cc2f0418f98ae132c62b84b10172175c0ff83c30166255c2f0818f196720543b388db08fa2522657c059040e465262bc40718ae0f0c4ab8b3b1e8d315e20385d70786255c05c81ff0166063c02c81af12b625944a4833709663bea02dc05b2119007e2db84e3003e07fa285c4e30822142c5534bc3831e138c203815d0abe41b432690ed0a09007e0df85d31786138c0ae855f20da3f3c00f90ca878702e42eb83c303fd30e61d98a5e97b315cc3f343c3a4562f64059418f98ae4f7416783c3031e4804109927a983b081c5594a0b8aa6282a5f9c33713c52e86109801a9733260437289ba96f7263c37289ca96b712dc5034a438aae27ea447c55306e5047e8608553023d1f0e2a98a0c8c7b16843e142f58b3e16844f842238b42166c4f541cf87f202f42484179981a2eb497889f281972f2c62392f1142d02ce20380b90bae07fc0e780b90166032c5218001037e08ac2718a050abe41b437f8cb30c79032e059922b17e61402059c1cf000206fc115922b09c602e4065817904462814059863d0abe4c2a111c1bf05e902ce25885e1102a1d9c2508c57111e02cc3f44179839e290c06581cf000206fc11584e3017228142af906d02f21bfc31e40cb837e00040e780cb04460bd62dc93c48447032c91580b90942315c0598bf30aae25647c78b9911a24cc449840cb8a8606fc00081cf09c61744208841319d2150c0e784130822138c83685d70ea2088c2eb8751039e2d6c91580b90166032c339855712b22e6469340cb8a861044271906d0e12181c87688e1037e000436284a5095a09b4065836b06ee0a44869851d025e155c4ac82f512612d6e2a181cf02f2290e34585b9075a1d2c37686e70d7f10445534179839e138c05c85d70ea241b4208841302f2088e62b870301ce12b455391dd1fa61afc94e92f282f3104c20884e320da1bfc00081bf045648ac11190ed0e121b5c0bc8b5b1486039c84d8fd300f2147401b9338948717442578fe514852d6e7e5818316b61aac7f2851d034606941374b5b8d9209a415e93a11d962daa280c5571295085e25b8c38839f337c20380b9042e11cc66d821708e61be491584c50172175c3a881cf02c62dec5d041cf8bae1d4437c850116b60cf40e786e3195d2d6e37c8bc1183a0af45ad4c1d8dbe14d45bdc4b91ea514062ab855316f5085e05c85d703fe48ac60e84070172255c280894f129a24bc467894b0966085c978450192ae25b44b288db127624b44ad833d07ba04ec1da8500983b101c05c8c1d273e32ce5d385e110161e3c6028bad106227ca60ed22b01722fcc3b585e1102a1d9c405878f1966223c9788ce113952fce2ab8cbe8677175c3a8430d896e1da2111c0b3061a223c1118731057a0cec5594223970e2f8c1118ae0861b272c4eb89a313ca088e111830c976330744fd883117612e865f989e717424cb45fc4b7b857a2dea676c2bb1595336e66d896c94db12dc5364ce98b72338c2cb4ce7806240d2671c5b908be118480d8fd30a3533861da87e899bf175c05c81fe99b7236c49d932d12ed332e84d8bbc999307049624cc394ea046c5ee4cc1a15206da65fcbfb196f0af45bf4cb3981a32be15e8b8c977b2ef4058801a9953069c15848bb876e1fa20a9c3ab003622ec0a981d49933384c1258ed6991f1af470340f79cea38bc07b8ea896e30b6490041cf9e3606cc7b14163a0d22eac36f8ba48173073c4aa8b710172482c4b28a5902c6155c203895a82c7058c49d833d07161674647849d11e60edc1b94c8f89c6170439681bd0ba6165c22f8411203502e60e79393039e25b44aa8b7103ce12744798611076e20543b387e91276081c05c8907057224b262fc55312b92dc69058b7118be323a620cc411a292dc61d58c8f0b7632a468a815720d618b40ea80ad11ee2dc49a5840f240222ea5b8c5bb081e2dc2647c1cf2726073c90581e7093a50342ee880b1f0232225b8c3ab02aa19745b845118afa1442644c95512ee1ec44b6488991123452338c6710c1d317e68a8ca9188347248354c2d91da239c3d888f08c7b25544bb863d12752ef65de801a981f167c2cd896a84a309441274c078002499a5f5c4e90a812f7e718936b1d552f0e9248680977b411c7d24ba78972501a1adc02d0561)) (q (ReplayFast.packedGroup 6 0xddc1d0803325220a4420386b90ed64cd2047ce39020639f2019c01f03ea175c005932106f60ddc1ba85d107420ef431f80330332068c0d8807300fe01e4900801b082211848fb8d3104162a9c8d184e90a8243b418a851d178500ce00f800b264250f4103801f06ae07d400586870db2082c2e881ef080e12c499083b106f60e841de852904de0824329865b01862a9c23084e90b2e1664047831505de22ac36e8c7d1012202c4068f7d0f1e1d8c01985410a861c9439489b90ed217f41848b9916ca4bc45a949b98db202544c788b314ad00ce34384b102ce06740198ba6811f025400f81f503de175c005932106f60d5c1d083bd17861afc2af808f02ce42345e685571d6e2dfc0698a7485cf0b9c12748ab862a0cd498b47458d8e1b1430f84070d5f1044331463f895a1abc31f800b0d661894203866304d61a1a357c01f0742002c1de86af0e8a1de620391948e8b127c3bc46af8016007c1d0835707a608241ba83770d5e068c0cc80732402006c24f84a501260a3c36446af8d4607d428282450f4a1d14357827c879b00041d08e8d07a50b9e1e682e68ef3002c343474587420a441bb93208d0f4cdc08481011c01063e7e387450b7248ea005c01f00161e9c0c78c750d1a02f4343819f19ca131488646878d4e002a282c35704dd0f4611c83d109020e220c7c01f00160efc13883a10a52063c1a6818903ea222c093877923ba18aa0c7c01f001614a42eb81f50ef218ac3a786ad00ab1a1c0cf805503ea1e9c1df8271074203a400083892696063c2e184070abe3f4c282418f87421e9c13883bf031e43423bcc01f248a002a093c23b024d14a66a2877887a30b5c11d8528866b1cb42dc826c84a34e241a2412382463bea005c407003e1d3c19a82510962007c005822b0742175c1e888ab0d7607bc93989b900aa323a128c01f0e9e094425c85d7003e002c19a822b11560e841e881ef28122b6c97f8e0723864f82128c5d7003e002c19a822b11560f440f78251137128763038faa866b002c8ca833493730ba40a289b8866b002c00f85d707a21d3c45583350962287464d8c8e943b05140f782e91373177c4058f81137248145588769145126e6550876914390cd62eb88ab003e002c13e833509722b6c98083d11936381a19ac01f07a2002c19a82519936094219ac27d0bae22ac0059301003e1d3c005814507a2097c2eb88ab046e338417485df0e46202c9268f810abe0cd2192c0bd08262ef212fce9101fa384a11bce2901fa3a8a115c1ef24dd023e3b58a050d7e00ce2ab8cc28017337c00f83a1079e002c047804d03de06640d89369207641540008779040e097c67c818f0065049e3828326811f002c00f83cf0742175c04784e303ea07bc2af820b1156101c09381890a69049e9b494090abe138c000842f252210043bc80b98066064c92c8a970a39023e005801f0742023c0f78e0c811f101c005801f079e337c1d081f503de4a443bc820b011e06241158ce904de408493982370649023e00f85d70742337c1e7800b03ea07bc94887790e9e22ac2e185d12812000404780b90a861daca1d8c7d0d7e20244058f7d1f02049c4dc809f170d023e47b9259011e32ba192c88b23b908ae35b865b064a0a4205cc20b26d222ac01980b9031e196c6749020806717442a0841326ca49f2005c00119de00cc005807900e62ef40e0822a99df00cc005801f19be33bc03f855f0332138c1e78079034633d42bd802699eb423c3828cfa99df00cc005855f0a212f3610390608a23138c03f80790332068c10584010a3214742888bb18c9a43b254bc58121cd00b6018802d0a3100ce01984c519be002c019820904fa02c42af88f7036e104c7e94033801600cc4e4c20b0312138c2af85358ba215042088703154d00ce2038cdf0a6a00ca093c6e51516481452b403399be007c104800104fa07d409387a501861ac432d808b220d002e00584c5006526e64e488011371002e019801f079e337c2eb800b031233fc54b432586fa09d419287030c1d2a5e3a786bd041622ac37c826f046e2a9c2748cf6801700cc00f83cf0742175c0fa8a9700e600043a7820b040e170c00585d10822126405c8596952f00cc66f85358d7a2a5a019c01f006606c413e80950aca07bc0fa85430e9e4ffc10386bf097214d235fc5e11012202c7be878f19dd0b6e16d878f17610b6e7c0878f0efa46f2093c1f50f4a09bc093860b0489049e0fa83cf07420824103904b01860a1c00c82da8067007c1e78cdf074200cc34681f5179a082405888f7024e01cc0d18bbd2402082c16c86be824f082405888f7036e049c1039376979b09f4248807f236d00ce00f874f19be175c5e681f50066340c67a4033979a007c0fa874f0bae00cc681c02b26520004045820b0ba234c45e184e91aad00ce00f81f5179a0f3c66f80330002007c3a783a10bae05f43d285d1115608248259047031e2f0a67cc3270e0a33e25e6c01f079e337c1d0827d0332068c5e68cff882233ee12f8cf984160c8416b8aa6979b09f403c80730ef2082c2088cf9154e1ab41c2820722ce4d941444127817a2ef40008287024d062e0c58bcc99f30a44103820b06fa411c05c812c99ef1c0c36d4cf583ea0624019c1b7006642a400c820702c933c6358826e99df2dec3be81cb072a2f2a25dd0470975) (q (ReplayFast.packedGroup 6 0x1ca497b850f185100765a7801d1a362fb419b83d117d9007668e8d1b03da47bc5a78a89003a2f2401f8c45093e151e15f8af2893f0d2416783c10d5208bc1a18c971852044437f81670a8e312200ecb4f014a03d416e833d057e2bcc03d86a9069e08bc9298c290cbe3314110801d006a395c6ed8e53083e1e8472c849f1cbd34768cd8b949a3707cc50a47f383da2a22191c1cd0fe60c8a0acc06f003505260a481589a2f059c9304d11869e4c3a139c27323c5205e1ae860e85ff0cdc658401f87520dd41bb82ff0e7a007a1aec45f102d0c3e187835d0c7d21ce19b88729493498c1e583b51491343e2708549062508161a08aba801b00340a14203840608143c54d0d87ba39aa684c5af0a3519969a48cc68c570e7433243cd8dd249021a8cf2f201e1b22188c3412765047613883bf07421cb4293874f05be1a2c3d5811d062a4bac2c1862b079a4ccc974831106a1341e2bd857f23c934162d593ec915f1cb445790089a074754090474b875a1d2c95192e899ff12949ba4cfb9e423cfc2118e28955b09c41e08aac99f3037c00d45478a8e4a4a67bc1250c1133d6370833d0d3532b61d98518962f3e0465649419282027458b4cf184ee006a677c6a715b130be1198c2e93930e8c2dc91ff0e8e1a0c33c86e71392406a675c2771731339651f82b51495338636e93ca99bf0df41b782fe8a5b3e041c8873906e619cc19682070a5a2652661c90f1a02233a657c805128d329e36386c30d161d42647c94105862c5a52dc3b3076e296a61cc0e30d4e443435f82aa8897112c2f040f181e22eda603c65f0d292f36314862d13ed228625b88a097871a9494f4ba78d4e34d25ccc3c1208908560008214970b0e345a844bb897627ca5b2c0e326191d160718bb68d331a9c2698744823b0e8c97583bf04e20c543d5868b0d324ba4134811c8d331a2c8ed410f8d32043c3d54b5586de48425a9c0e30d4e134c90b8744967726dc15b88da9613134c6ab86c495d712cc25b89109393355c4e44ad38de61472238c59d08e12a860509422952f2e5c4028b04918306844e5411d823a1b2214cc8c105320a5c7454a0593ca340458e49c98cb21b1a4dcca3f1a02263a489d23f20f1065e0cb809f014226920cbc19711910fd62dc83f491833b9414a8ea489071a7c24143e389960f8a439c3b910e50c660008318917f06f49ab48ab85f2301a452c3c111811c362a2870c8eb705f43ad487f86fa329a397c72f16111fde0008b548fb30edc61c47ab875a2baa3bac00b11491dae21c87d88e4b09c44af46bf8ee62e121a1c3c1068514a607a85288d5f09ac8bc469b871e1fda31fc3b70ee918ee31d887e80db108c0364621875a1a2c3a542eb8dce1bb417545fd876a0edc525458f8016244a290c59f07220dca28cc5a1071e0dca241c6a30905144682492408a170ea491f87468977340459544a38b4216744e04483a0361ab407642eb9aae0baa23bcbd5100a2c4a006c785001911c645088050cea15d423843d1876632c21e1c2951dbd0e0ea178b7686b7118c2514253a1c60ac201cc221007200d4158419f80560d6a02ac5d1066a445200fd05b247d002e00f83a10016015498983bd077e09c420987ab0c95015600f800b033e015210ac27107a1067e3468c75017a1a9c26292452132067c36180ef03822b4a02ac01f00160efc13883a1042a01541a6818903ea222c09391dd0c56491202ac01f0016175c10a874f0d4e413c0fa80550c5508566a2838281733f2c21f400b803e094c1d080b9077a002c1a9815d07a60dd410a82ff0a16104487640b98172002c3bc80588017101c005801f03de127412982ef03ea000421783c28173094c4e48207003e3f2c05c843f80fe198428240b9803e07bc1298001085e07d4104820b080210fc9b4929107060f3c2af81ef09c60e8405c443f803e082c1298001085e0824200855f0a220d5c2e8855f09c6141467886bd095e430c20984611fa614621e1c9771276236c4ab8b3b087d0b9e40581a19f020682129c01f08ee0b9c1e183152512081c3748d57080e094a1e1c01f03ea002c0f783c285cf002c00f847705ce0e841de852712da24ec46d886912910b9e005801f03de1274173896d272617744058f81117d11de00f800b0e9e07bc0fa83c3893a236c1bdc97712da0c961ce8494861333747ab42e783ea238216dc2db1dbe092c70c42db84aa163a115c39d0353172424a41a1a3821482019c8e325e2230a005c1a90066068400f800b07420ef43d541a1801600cc00f83a1034206a41de88248353007c019800b07424c4a019c407006606a48ca40338066007c1d08ce10d1a450c00580330db21a1c6758477090617446648324835300cc00f83a1035207bc9b494090d1a104c25d41a98066007c00583a106ae0f4c1ba8209098a1a1c2098199034648045de4033880e1dac0d4801f03de002c0198407045607d494884a1266906a631f801f03de101c1d0800b077a00cc7e587450962094c8ca81a884a70c5494386210d5d06a636c809503ea14a40d4825327460b9a129ca050d7e155c16d880b0bbe172453a41a9940a094a019c00b0c7e00cc1038309035212843634309803e0e840fa81ef00164c841bb803325220f0c148820706ae0ef4184826f19d21a6c122860b0d161bdc20a4309803e07d40f7800b2642) (ReplayFast.packedGroup 6 0x1ccc46488a11382219c3a085dd0af232cc9e7486783ea20247be8b7a891b17242468aff092a0e740fa89a4891b17241cd8495124a22845c081f5138648bc91984b90a9a12345c448398a9a15e2207c10b10ca292c2e48b77076e0e441ec84951efa3de40ef8167019a220c2a1854d0aae20e45c6815d11ea26ec433887b10f201f4207832d0fc2271243dc5570722167c9e7887b16c221f47cc8b5e881f44f403e84df081d26ee0ae834910f22dfa433c59f0b920e4424a83b707b23df47bc81df171a219c4dd811515f62bdc03e83370fc126ee4dd89a5066e4e0247ac10b200920e62ab854d0a860e442e483b707b23df47bc8167143207cc3ba84f320d61b749e5883911ea50744904a198a9a17241c8849503e61dd469b488390ca0e442e483b707b23df47bc81df092a167c0dd872b0bba1484405832d066e1e3c7c080b510fa4f2c36e89cb074e05548e98b6a881f103c681487d808e33dc0e4486790fa219c4e284d716f921f6023839113822d8c43e8b5f02d21f1c3c7860890cf138c0ae8cb321962d8436e886690cb042c4328a4b172e17240fa888303f20b244b3854d0aa61dd44e1892517022fdc57f488383ea07e4164874f1a7a17242ee88091efa0e7c69483bd0eea35dc5b541e58b9207949198b011aee2bda432c865172e220c2a68b9091071ea42a98b8c90cb042c4418a4b10ca2e5a006c025001921965bb88651432128c3518d3c9433166c2ce857103e613cc2958c1d1432453469b4c1d8d4600fc5b1486596ee0edc2e48c1d1a8217242ee880b0f1e4e3406683b71a52272c69f8b0527da01ec680809510ca2e1a694c5c91a5130760f9892d058a307469948838216292c5cb85c916ee0edc69d88831a83081c69fc9cb1a5e2aca441cd3b0f5234f42e485dd102a1d9c69f880b0f1e4e341db9223008e148c58289cb11060f445c64d3f88fa272a69ec5a10b36270a69dc1f3001634ca69bc92505862bfa699d42712590f461cc80610132072401283d09a5f0d0428c4c1b869206243828651064d12364e58b8d091a2dfa39dc3ed21721cec60d4d2d82de046a694c92d160a48cc4e54d258722125268ec3a90e91042e68e810b03de2dda691c60b2311347668e810b03de2eb24eac9d524662c3a690c80b0e1934760f68d1c97eb15345fa4d1d821607bc68e4d1f8e02252268ec9550706081c15d8ad09a370e0c4aa447788ee2f3a4cec6df133931fe0df85da8c333e043c7839d0efa3e2c39c8095025e19cc30c4c398e022fba5fbc4b7245d042e0f6810a9737155c28c4aaf866e2e6a05bc0b70d1a3c62351c3a9155d0fde35184590e5e355c92783f7255128262a6855314112e1661b870117c51c667b28f0f0e323d6a26bc4d700cd14b62de88a7256d042e085852d16b92abe37892b68a5b14b4085892c91f31d04405878f139646645c3452d8216454c1628c1c82170af449d82bd0a5a22041e4800b155e1cb40f3810b09e6171c47083b5170a0e3c15c8373040e23e25c2c1e711b52abe5578ac58a9a13ca557c7a92709042e103810a94930b0c4d849278aae154c61148fd8056418a296c1e7057a25dc1c888e1076a22043ba83a50b8e0ae424a87410a9a202c2908f81065a0cdc9e581a10a5a1b744c988d4913f202c4154881879250fa41fca1716a248dc4bb483387222e123ffc54518651fce2db87fe8dfb136c37e47c99efa367a054c0b30151004e009800f032102ce3e480b319f51f2620d84270852387a054c0a91c4d1ed60d281b3269a20ca348cc431e3508f611e832081db1a4437680ec8e970ddc1be834f06411c46823868f80de134c63f45ab8cba104c8ea45a78f5600d42698c3883af16e4373862083732a9c6ab8926821f16e43a5401d803a07e460b401d83da00742a3810f14ba0f2400e8d1b18762fb42d581d7066e06e43d5410f803a043c2a3c0b70d2616f4388410f9876043c1e481d6821f043c00e449f87b6451200ec01d169d0b9698c8413092d00760f682e5003a1a249518c4503e628542d38967182e47bc24f8bed066e2204031449f85ca0ea400e8689254631140f98a1512ce305c95b86dd059e0d2424f8c490cba062498c849723c21a3a24fd1ef1512136c2a484e10a8e0d04579849f0d1f0ad45ca45478b4e018c24d80950f8e12443f6883e803b07e400e443b8d4e10ea172cb4f03f2305c172801d0d1e151c344872d09b61a9c22c842f18aa44343e98ffa8d1f1a3c5ca47a1811203247e991928f230374921472985aa052c8e242e583f22f2417281f3142a2fb44348c4485cb2f2434781f305ca305a37fc55517ed0b9650a8c45172a0cf43718d0f05ca0b8c6248af3059606241a78c968d1f0ad460b401d982e007461d450f857e0ad45574493892e124a183c459060d0b3655d82cd1589123e26b85691add0b96371813b25e21e4417243f987f2123a249c49109260fe422e801a8273049409c875887a304cc44f4205867a081213ac68f244900e61d785c123d600e20ebc01d03ae2e5413a8bc885c30f7477a4275840e0f420ebc2dd04ea4d0400e81f30fe60e2c0eb8a1514921f1c3c787b525e22fb462282e10b721b7431043d185722bca13ac01d1a361fcc1db81d707160eb4345833d11fa292404a87c70f920a443c7876304ea4bc462284d30b72188436e901b0d461b0c32986410cb2)))) (q (q (ReplayFast.packedGroup 6 0x9e635d86b51caa09e41564af7841e457a577c3a90d124adc2de86ef0dd234ac38f86c30cb63952576c3990b4207221a3c347261d094e1299051156d28661e281bf206e31da500c23b213d27167c08a17012226da4ddc77d00c224624dcc1510035258e26d83a90d124adc37786e91a561c7c15586c30c8a48fa45cc2771f490fe60b78ecc86d316dc22c80e101be125c1fc801a80d301a41b482e500d2103c08588b903ea07e44b389710c0206344b18587061a1e6c59b92c91401258e51d898b17ee29e245cc1f90af10b9603482e503f222e2436cb5110da26da45cc10b081e22e44b181f500161674186891b001626e222dc58f022a340422d896a937316741868b3b022a25da4b1c00b117207d4164895d8b921674186893f8b3a246c9c988db124748c468048b983f222e400581f5034122e60fa81f90592002c1bd880b0f1e26e21bdc59d18fa12dc24e93ab0bb90b9603481f9081e0b94034800b06f607d429aca0712ca17242c3879b0f1e48dc59e437b870e07d44b393ff0a6a0dec00585c92726161c3cd878f056e20fc436c32516890dee2e4873506f514d600585c90b1e161c3cd878f0a6a20fa2c7c8d90b1e2352408c557165d163e44988c68a6b283444989b685cb01a4207810b05c9056603a815885cb07e453d800b05ca0e1c9d582b713850b960fa82e500160e1c4c7839d147e09cc1f3d11924661b7c64042e592ce2a2a139c8ed093a1252034c069081e0b9413943079422504c4ef42e58f26081c15c8aee84e701a460941a1951628fc08a898e823f30644f98115165501a608f8069081e042c13982e5060e0f9c2ce83bb0b1e150c2a9855710220684103853505722ba229ac34903120b3c1d284e302ba4af429a41a1871e16742e4886d0342177c03587c7080e2d7c5ee486d880e30aa408c5570ed7101c4fe458f877617242ee82b9040e2bd40d089a287cf40141f38557080e0ad459943078cba0ea42c783070ee9163e2ce830d287e1ea41f38553056a2d121f3c2b909a617242ce85dd056a202c3c783bb105a03344db8a9f1a0a01ec1f342e58ed607cc2ce830d287d09ce034840f05ca19742c782730b570ad459e458f857a0ad42c7421392c612544ae406985ca084c3d493c3023e103c2d5881110da101c034855717f5225e2ab89e690db1ea460c48678016233c4a98115121d20463d493c309e20eec601889713d21a3c2ab840717e11a3e1ce88668b571ea49e181f3180a0c344aa421385ca103c08f868f04264e5c2e485ab110601a639583bb0b9206ec41692230bba202c3c789f3073a01a405a887c8b572ff419289e884271a3c9cb8c0510221dd41098c188b2301641f142138d16084c1d2865d0b5616441484811999617242ee880b0f1e12ea3b5c1f30ee91c464878893129d1a3e9cb81f300161a3c2a9894f056e2c8a347c1f30e6a255208fc10b081e047c34789bb138a1c442ab840714e906861d283911016205449f81a08e230ed44c782e70572081c17442e78a320cb4173468f8e222a2a139c2130b5609cc347801a8e23248c1d4865d138a0c1e34585ab04261c44148411f821629aa034d0c110821fbc36f839d0b3a047c24a806921e509963c78f810efa099465d42e594320b942078af709e6136c18381f30ed6312c40885431426019c2ab8c2690230eec2e48521056a0cb450982e716951dae1dd876b10223fc42e485dd10163e0443693ca8ed7172445c8c3f1422154c1e8851916920d041038aec860f13cc68e86890d4601643b5830695ef304c50cc2e5081e2bf40268af7070e28645ae8b61880e249a5aed3ff0b92177415a880b136e2d449038b4496030af46074aff8aa62d1257ec2e5070e01342e48af715fa1f9c6064afd90163e0460c8c0d218227ca57bc65d074e16fc0aa81d5082602ea026c459098a174439683a91a3a1a242de9319286e4adc02c8cc9006e1ba481f804d010e006a513c55717f10b96085840f05ca299c15c82b5144e081c51d42e5870e0b92540c59f0b422632172c2e5143313143ba8407016d0b9617289c5856a28fa4e1c55314710b961728a691376260c1c3839d14ca486c24a49bb83e6248e00588fa893f131424f42e594d61974172800b145924862629144923b16842cd89889023167c40849098b3e166c54048f5907621147be876503ba345c7c548c180f6059c92848678b92488c41685dd10ce202a441c407273d0e1e2ed8387085d21ee01b80c5818a022c45f48678f1e21f2432c5c902721f9a246c55720550f461db85a10b92154c3f3938d0a32488c4058047066e1e3c1e8440f81722d721b4c1f90ee90b9e1d282e70fb507968789250827316841db85c91012202c7be878f1ef2077c7bd813927d902e620781f910ca103c1a9839f0b3e02e43ba8741101607d446040b9821621942078a4b0b920d4c1cf859f0e6612340fa80b9121226941ce81e50a9a155c2bc8afb19662bf425b922d0a2507961ce890902ba17242cf85dd1012202c7be878f1f0232942898737059e2bf436e932f03c902e6525848d06a60e7c3998867022a0da42a1854d0aae15e427180b9124632cc49040b982ba0e7c88c86dd132614748658631007a336405c840086d30e6c2e481bb0b3e1cac2ee923310161e3c7c08ca503961ce416582cf050624741dc836890cf07d452585c90b3e) (ReplayFast.packedGroup 6 0xe9c9418cdf06ea00bc84c924a910722d443fcd7717ad21b60aa83a7059e0d249414787a466285a112c0650b9208949ff85dd10161e3c41f471182924a0a322c9f124662ca2112c0650b924ffc2ee880b1f0205d40028645044a0d4c1cf8c8727fe0ee441680cd06020efc1be924a844b0d4c1cf85c927fe17744058f810d8248cc04886dd0db20894377c00102911b6636f89dc8d83172443646458c8a48cc04886df13d5191659190c1135512865328893146511061678c8680cb001407888dd073e0d4c1df81a325060df4167924b104a0192113cf87012225ea0bac005088205541138543089a05d4113939d057e4f7a0a0c1e3036206bc55b90a70de605020bac175044e150c2208155000a11360d790a70de6078c55b8141805605020bac1750b920b141618a9d1a4a2a62113c175088205541d38005044e24140d881af0792175c1a087511e1d089e113938d065a0334941837506fa0b3c925444187920f96078900486f71b748534175879205d216dcaa127ca28da113c5c90bba20543b382db198e507a0a3c4b708e105161bd8a7a800b051c1a98005028a1ea41138883044e00140a287a908820f943d482c50883154c54c82c312010ba62a98ae884a7154c5f44227828e0d4c1a481b3000a051411387a904a62f5c1dc82e887f301349cb42e9981a25542cd882d00b20ba2129c0f1028e0d24113832d0fb24f642e4890506e60e3454f4227828e0d4c0bac0f111b905160a3835301e200140cd81b306920cb4279870b044e153446e814502ea0fe45eb422780b2200a0bfc3b902de14ac2b8922282eb05d41db85c702de488c31f859b071a0b1448a4175858a0afc4864145828a2b043bd8aca828b171c48283b724460dcc0b7817e800b051c1a985d701e207fc65081a5036605140f185bb000a15342bc84e3080e176c92d400585ba051c1a985d701e207fc0a284f10ea207140d2819b03660d241498e391d823b3c02180050f021f3446e817519b234520bac70b0af23d940b78825044e3bb20a2c14706a605140788349065a094c0ba8407273e2cbc1f2c2bf27390cee52393ad138505d60788147065a0b741a98349028a094c29185d70ea207fc0e281a5033606cc6d58e391d823b3c0218125004204f43c0878702ea1eb42e8833b0b324e640af879d20790cee1dc85d70ea20b6c416895505d303f471c42538af21534129859f0b36311a16dc5c9076e4e0c1b9429b82de18fa129c5c711ba1774404880b1efa3e046bb825317a22f542268b1284a70edc2908912828b051c1a985d701e207fc65081a5033606cc1a4832d05b6051412981e30a9a15e468a8037080e176c6204253920e396c14d414585d2241c0a281c505ba38e47608ecf0bba010c09280211012205409e8f7d0ece1e04129878702ea1eb41dc80fd10590b6e0a3835306750a6e2a98aca84a7094c5608d771441094e46e92631aee05fe1c68a90828f05fc2eb80f10e22051c0aa928b03fd051e0bf85d701e21c440a3805925d607fc1588cd5156e1bbc374837506fa34ac96141478e5a1c44167927105da0a6c424814703fd05fe12985d70ea205fc1f2882505b50f9607889070bae07fc3a886a707ca0df455183751fc50f9655b933909421b620bfc17f04a7175c078871104a505fe16792710782175c078871102fe32840ff81551a164b340db92bd2596000437a93890312057c5cc933f196a0a7c2eb87510d8a3ff43604149859e49c4176814880e301c44a142ed838633aa0bfc0f10bae1c440bf825380b24baa0bfc5d701e207fc0bf8ca9156e0b4c1be837500b247a47f1924082ff175c07881ff033a069c38886cf08824b3443f855f0ad233641ba82d302fe18943318d2b24a905fe38583750bae1d441f28adb02fe0bb412943e59fb20f92220c5d701e2069c38889910c4a11042b286630c164ef435286452202337c1ba82a88883175c22049918bae1d440788711034e1a9c36386c1098a32d410d8aa322011b3e1e082cf08fe49c482c823b0ede4af43678001127f12047ed4711874e3fb223bc71112a50f16416938d077211da078c1ed01e1093e4ca8337132d03c60f390bb01e105fe70c82591e2903c60788c7b230a031c255820d221d03c68c280c703de31ec8b984ab033a066488780f118b224fa078c1ef22e624fc37586f309e6171c63d817f206603c42eb8751078a06fc00082fb05da3f6c20488251ff6093c57c81451322177a078c72d075203c41678181069249c46c5905904ee08ec0a48a1881e303c41aa83a923ae3f5c617837d143124fe27985c7158a50ec2ee880b13221e3c49f82c5097712ec602493f8b8e24fc4b24991902a1d9c405878f120e2bdc4c84b378b361c3427090fe9527330c4a6499195262a4423e8990965f0b041628afd8aa62c8a57bd2370586265a4a0c09f1281244e4a38b1b05822b1a3e9cb2b089a3032227c167089d1c564c788f3243a28fa302c9d915da2c4a0e3c5a12462071a119c27701ba11740558092846309bc1188481041a09bc00d9051277e08cc81b915f09da244a13ac4970921095e301860504e9095622c87d284a7095c12a8e3b0e2a38f2074c0e901de094a3cec5d108b232fa28fc001173105462db84e702a2336428f46bb8f3a202a350c23104dd0a9e5e18af7054e0ab435090410de6357a325ccf10c95)) (q (ReplayFast.packedGroup 6 0xea41a4872d02921dbc37482cf257a49c41e08189024e24fa17fc7d914be0bfc53d423b81e20ea4396868904ae4adc3748d2b0e3e48fc026818d2466177419c880b059e0d2493882ed04761e3c4d780611fee025424884db0e290ce61b387d90a320ce457784db11e50ba61b38a6a850b17242ee880914260d8c4f2428185021f0c1408a0d05020a141db838d0b92084c2cd8611271a0dcc911880b05860afc06681670f1e236c4b1832d1346281c19b930f14090a16109836713e50a061cc8281050a084c1e882538c7a0edc493896d00fa1f841a0833705d21aa412943d18c7a16842e485dd271a202c066878f1a0225b44b18c32860718f42d085c90bba4e34404880b019a3df43c78d01060635dc61b42858502084c2a9863d076e0e642d085c9075217749c683732446202c15f80cd065a059c3c794511a0204bc19b828507a2148c1818361859e0f043b7847f14020c82181c94912c62f8a142c86f068e2242140c21306ce332c2d083670b9248cc2ee895510161e3c03084bb012a1a2426d849115de3362139c76b142508ae1e08430842703c41098a3f042626dc1098b45045609ca09cc7210e6d02d61db839d0e5617240dd85dd271a488c405878f016a04e443e427396a2084e0788281131e0a041b093ff01e20a1408a821307ca29ec3ed85c508b24792109c28507320a0410980f104e50a1614080f115150a061b0821327fe0a141f3844103f20e6c2e48281092a27aa140c5c90bba202c7c0839b0e72024439588091efa06ec1db938d0a423de415f8281019a059c4ce878b068e0c0c36c44418b92084c142858e87cf17242ee88150ece20247be88d903f227c41c6938d1ef20afc066816713420d1c5af89e2850b0d849ff85c90bba202c7c0878f07320f9c142873887cf4ffc1b083e7088217242ee839910123df49c68f79057e03340b3844d17de0d1c57a444d903a2052220c1f918310f9e109897687cb202c7c0839b0e721e3c142436186c203c463c436186c21724505839b092a28321b0c3610aa6311a1b0c39904260d841f28ccb124e0edc2e4854300fa1f8419688f50e423e1a1b0c1f92725084e07a836101ea084a1b0c36107ce172491993ff0bba202c50b89c50dbe2832218c22f02210f9e3608360870317242ee880b03761cac1ce8495016a1a3a1b0c0f1131e03c41b08227a7fe28e411388450eca1c521b0c3e71515089e4bd90c1147904ce1678343089e325a074cafd0c7a01962a989b0800b0014032872d075204cc1138155056206bc424837506fa492c0cf80e8844f01941d480f106c240120bacc5b0e1a26c2099c2cf06921c42032c17500ca04cc11381f50a020a0e2a684070af1089e0998065086215e41138557080e2562113c005044e05740ba8065026610c42bc844d073e0d4c94183810a86429c36e80f1050611042e488e1012221143f885df08b710bc2039420889b140443392d51299110647888c3022a155c4758cb311d110c62a68064877f12c408d4283826601942a685570af2101c488413380ca150c002822702ba113409942178a9a22d2099c22702ba01942a180050bae04cc14185c907ca0e7c1a990a725061b741c0854d0af20efc21784071486085c91743bf8b3e22840489119108a1fc42ef84b9085e101c4fa42838266089c0ae80650a8603c485386dd0a9a155c2bc840714e504ce113815d00ca001414183e5073e0d4c099928306fe15342bc85db080e155c1658b2d166226b458a927707724ea2165c59f0b4226d2141c06501e215342ab8579080e28d2113c06504272d8441c41418aa62042099c353073e1104002406582ea0014078814100ca05540fa895311ce243c112859f0b9217740d8880b162e429a032c14102ea001407882dd11c20194278815d026617242ee880b0f1e084c1cf835325060b3c113885b123223644a389bb15da0ee404c80a3244620b40b4809b2541089e16e815d073e0d4c94182cf11c217242ee880b1f0213c441b88e1118e243442683b90d1d084e47085c90bba202c7c0878f119e254c549886d1f0d04ce0ae88e111e2230c46f88e7022a0e7c1a988eb25060e04038880b18b6220a038cf810c321b741134065828223840ba800501e20a4c112839f06a601942e4858f0bba202c40a878f137601c442d891912d62bb40518133025e4a0c16789470772488c3ac882c80e317242c788e10f1e26ec04a8f8103761cac1ce8ca519760b2c167867319b20efc22d828304261f0424883b9096201c21dfd0c11229089623b85c911cd0506002822502ba05041128175000a03c4218880f0b920efc3c38b50910710bc2bc43bf8b9205742cf85dd10163e041df883781221b740d890a6877f17242cf85dd101605741cf835325060b3c1be83bf106e0ee441680cd249520de7c0878f13521df47c3886d1281203e078880f14520b0451e480f81e22a04112815d0c8a203c2e385790abe429c36e9119131d203e2ee87dd90161e3c38a464581e228fa218c15d00be0bd446e85c90c8a1774405880f1f021f74441839b114248cc048873913d2265c36e86731af620dc4f392d90caa12e421848838b9217744058f810f1e26ac93b8f87164221b636e8618844b05d411281f5183201942e4859f0bba202c7c088091efa0014112886d02ea2cac04886dd110619740d7886d02aa) (q (ReplayFast.packedGroup 6 0x12c42a18bf500ce2f3c0a28bfe86c30e640fc84f105ba20244058f7d0f1e072c0e480a301320d841694347982205145ea4231842e01ec1aa872d0752200c9518c9d0d5a1adc341870b06ea1e44118417f803e05a40fc81f306aa01ec10b806b0b9205742af87a9036e059c0bf834706c30ee45eb434783ba3df41b2417f8b4217245ea83b903ba488c3cd8a270f1e4b546808c0280d7172416e815d162626ac0ed83b90b42157c3d481b71652059c1c081dd0236155c3cd806b02fd0cee09382d0854f0b2c9f583b70b920b740ae84f1067617742a190a70dba0d1c39b8127054e20ea1a3c74116910cee16593eb1012202c40a8f7d0f1e1d9c7bc833b28520d0454e433b876e172411d83d88673019c3a08bfe85c327640a289ec85a7077c0ee8047024a050c3c08753111a05bc44e42d18b3e0edc2e48365054f08ec33b412782ba1e5c423837b2795024e32e855f02ba0b3c1a483c124e2062459f8127214e06dc38186f3023201d4089915f0c1e006c156866d012509e60ee823b9efa1cac0dd81df040621f210bc355059e1654938820d0036037413b895e83b72c4c0a28b24833f26d423e8b1a82ff2c7c96a8b2082d304cc00f800502d2057c0cf88b503b61d042cf859d222e15340bf8be1128e1cfc25c8bda83b7076c1db8169033e22d400f800502be0d5409985c91012202c7be8f811aee077c066870b281e0a9c1ba8d0b0dba4f2c58d82c3128d076e0b4819f116a00140af81f50266076c10785710b3e2f5410b852a841f1d0445a41db82d2067c45a800502be07d44048f7d10fd067e00f816903c6057400285bb06aa157c2718257080e496a0b4c0f10bae320c09994630266067c2bc81690e81067e099946302d217242ef801f0002116a0b4c169000a04cc2e4880910163df43c78f81033e15e46bb81db041e15349f1420f8266083c11d41db86aa076a11dc133003e0e7c41f80910dba264c4f292371291067e405878f02d204cc0cf820f8b3e20fa0cfc01f09c6157c4058f810f1e04cc0ae883f100a024436e90cb12ca48dc503416982660b2c0b4819f0e8215e20cfc133059617240b485dd0bbe007c0ae855712362ccc25b92d5167905a60028355026617244048f7d02d215e40cf81db859e0f04117859524e20c84106801b02ce09dc98381da833f35dc58e41698266001416e801f04562d442788b1d10161e3c4048f7d0b920ee40ee81df10ee26dc02381690c1105de0a28b1a82bf00040af41458a9a05fa099c01f0de205740028355041a327466f837505a60b441078d2b116d03a616188f280cb2284531401f80ca07cc078801f026603a40328155074e00141aa836102ee03c4032801f01d20f24099800506760e9c0aa835506c20ecc9da814512121774161849c828b0f244058f81058630b2099c01f00ca03c40f9800502660d1c507413380ca1cb40f9800502be051445a85c701e2007c53e80e90bba20543b38a5f026628fa0afc355074e0b3c2ca82ed24e21dfa0a2c06503e60014074801f01e208ac0af814502ef28c416188e482bf19741aa815505620e9c12b874915de02ec0d886bd0d41051651f81330f961fc40a24133871a2d7a074c01f00ca03c40fa8a6a803f01940f9801e809b2f5c1dc816f105e303200fc065003e22d4002804d0b3e166c4e9815f068e15340bf8be70b2a33ba026c04d003e019445a800503ea03a409983b706aa05541d38ac524460b0c0b386cf129104ce1db816f158a488a074c065000a07d400f88b50b924f5c2ee88091efa1fd46bb835517ae04cc606401f809a03a400f859b058625b200fc23b000a013407483b70b9201942ee938d2446033400f880b1f020b0c002822b071a1a9c89c844d195e323a00fc16706aa055400f40e9800a03a4032836303ea05dc03281f50bae1d445d3939e82ef17242ee880b1f0205263e98c1881d3019400281f502920fe40fa8bd703ea0d5432e815501d2150c9cf83390cc201fc2fd81b708a6059c1df40e987720d540aa9223105a059c066801f97860d9c2e086a718aa016400f819f04f24572026c04d02ee1724109404d80ca001402688b5050203a4170859b0b3a2cd41a3c4c515dd0b861db938d244603340b3816f068e2c72026c2e10b3616740268b3485c3019457f8177029200149c680cd17860d9c58e82e10d122bbc91286b50e3d0b8659e8065000a2bfc0bb938d019a2f0c1b38c5705c10d9e2e091e90cf2142a170c06502aa17ec57f8177076e488c0b3800506aa06dc03f8b4516660cdc170436383ea512212bc65d02aa0e9c0af85bf03aa02bc05d88f704ad0d86167938906850ce6158875b0176095e03981b684772bfc03281f3272607d41618cca84272d145a88833092905de03280e983ea2caa032c0f1047628fc11d817700ca084c149836701d2095c57e42818a9a162a12bcb4510ee21920bbc23b042626dc042c5c90b42177440a876710161e3c4048f7d06ce0ea40428b2b1ef23dec24d879f02ce04bc1968361163902162e485a10bba202c3c788091efa0d9c2918b2b271a3de47bd93ed0f3e011c0928025010a05dc3c488770ea908ee140823b01e2263a11dc0f10502247410982e9047603c41748a7d02920b0c9d582ff07521a2412b92b709b61ba4695871f270d08ee078823b05fe05240c685dd10161e3c6808a7a8293) (ReplayFast.packedGroup 6 0x5bc4664099894229a2023c2dd000a042c02380b901320ad406e8a6a81330b74049c005021628fa023c04705ba001403485230172024c04c82b503f24f5a04cc09305ba001405c8099008e16840348c5b10163e0415a81f90291026616e8005017201a429180930132037415a93d681bb07e4023409981260b7400280b9008e16840e2806918b6202c3c78061056a02540fc93190975024e16e800501720eec02385a1038a01a4291828102ea20b440580cd0f1e07e459593ed09a60ae404a812100f6191a032c2dd000a01a405c83bb0b42488c0b78b1c808f071416e800500d2171c291810b00ca011c53e8093073248cc476849511e1024e16e80050216089a023c0650b420b7400280690b8e148c05c83bb008e0b3c1a48093013220e462d92231016059c3c79451056a04bc23b839f04a1026612d911a812716840e28523050205d439a880b122a481c48c40478776168429180471072316c911880b02de3e044a390c1128501ae2a6838080cb16840e282dd000a01a4291810b00d60b7400280690a4602e40498065287d024e16e8005017207144b3895d0a6901c629182810e6a246a035ca7d0fba316a032c5a1158a1cd2023c5a1003f153439a4005808e03c400281f3131e007c00280dd0126085c03580990b4207cc032804701e2049c08a8133031a136c038880b0e8217742a18557113104ce15f8a22824f0afc51440dd80d60264032801f000a011c0ae80f101ba297c1c785a1076611f419b8cb10f8e1f2c0318f810fe202543a08a8514f2063426d873b1152177206ec01f09c6157c04c80650b42001402380f114be11f43e38a8b1a0e18aa04cc0f1008e019400f803f0f52026435182fe813328ec7848a310a9a171c6564005800a019402380f101d1001603283c901ba13cc2e380990266001402380f1147a25ec2cf839102be1534784884b1461037606e8005003e019409984e30abe0d541e4815d0bae16ec0f1906b04ae496c37986eb1a561d4469a40dd81e201942eb8c82813301941e480f1200d0196023801f01e201940fc81f31466260c2d082e914d20454531809914ce1d04132880a813316dc53485a102ba157c271921b25aa18ac2468a6080cb011c7da8065026615e42d081c5008e03c403ac7dd0e81019600f8075070e03c400f8047010a1ea404c81f511ce29a490d806481332634461898705b6051a042c97b03ea28ca03ac01f070e071400f87a9008e03c40d08a7a80d71914023c16900d6011c03a8085042e07cc15f89a2810b007c0b481f3008e021409380dd013201ac03a83b703f2057409c85430aae15344ef89f9060e19cc6318142824f05a400f81f300d6011c03a80850132049c0fc815d0272155c0a892d513f9054603583b700ea05a40f98047010a02640938143057e26520a1c3371a4e19d45034139876e172429082bf049d049e15f89a08133007c0b481f3008e02140358075013203741c683b70b920f647be8f7902ce067c2a18521066e279206ec9e3028a284204cc38d076e07cc2e4855f033e059c7bc863f1efa0f645f94085808e05a400f81f302ba1bc43d486a30462429c2a182850b3a18040a289da80eb05a40f989b7008f01ac1db82dd003e05a40dd84f10b420e3c0428047042e049c0b48047042e007c01f808500d60afc57a4047810a0374035838f0b420edc0b482dd003e06ec2788047013201d4093c72b06ca0b4410181270a861a3a03ac4f105ba08ac03a87c50cfa44f204cc01f02d201ac06e8085008e057437886a302a20c0a023c38f0b420edc0dd84f105ba08c4023872b06ca080c7be868f1ef2150c460404785ba01ec2d085c902ba13c40238543033e059c7bc879b1efa1e3c40493ed1a02177c04a84b101324bec3a08c2481332f844398c34808f16841db85c90bba4e34911880b019a011c3c78f7b27da34040928025012a02640a181210f02136c4588752810b0374035801f02d207cc042803f042e0a9a042c0dd00d6007c0b481f302720a9c00f815d0de202140a8c543214d04e606e806b071e16841db816901ea172400f84f105260b7403d82310fc2054405a81dd027105460bb8b4881bb01ac1c7816905ba007c278855f0cba1ea4049815101ba0cec03ac5a1076e172411587c50f8e1f2c7be878f0fe23de40ef8f7b27da34042ef80cd008e049404a80a3013212c40a181210f0201d40378753003608cc458422b857e11f456340dd8cba157c2d085c900f6067c0b381871ef21e6c7be878f10124fb42ef80950962048406e877e812708ac049415182d2007c2af806b0b9207cc1db87a902a23de40b38745033f01ec9284151871e3df43e283d9033d01ae00f816903e607e40358279059e00fc1a4927101260bd419c89ab13e227b41cd874110163e0440287370e7227a436e86730b6e136c0a884928673007c0b481f303f209e401f82f500d6024c2e4834706c204541b385df0bba12c42a1833917e90d9e0b482cf06920f044058b5519490d860fc803f18310d1e0b481f9165509e6035874502d1077641d88451efa1d9413c417f8f1e08ea035c01f02d207cc0fc85c902ba0d5403d821700d605fc4ec82e10772157c3d481b705ea27c40b381dd24461e6c44b8f8125aa20144f4417f803e05a40fc81f306aa01ec10b806b0b9216840bf8231068e04541b085df0bba))))) (q (q (q (ReplayFast.packedGroup 6 0x1774405878f024d05462ee880b0f1e05a208fc543000a1784405878f02ea047c0bc412782a222ca08fc5430bc220543b388bb0a86178440a87671706202c0328127023e25ec4c082b5033a34444be41758a8600142f0880b0f1e136c0ba8223139a2c1c0a8806082eb150c2f0880b0f1e05242d08169a7da054604a81b10241052600289d6828f001452b41278f1e4bc4541411f92f60afc4bc40dd82ca070487c40b98b6e165c22e87f280cb07bc06e80b903da13cc8b9806516560af45824065824e06fc03280b903da13cc2e98183211e1934209814722e6079c06e8149246e1e5c4238151023e0af454b4151858630120a4c2b71395051e271855f19c60cd2093c0b903da01940df85db118903760f68005123624ec0f781e711b60374093896481bb01940f680b918fe25c205cc1e70171035e2e38447183102e60f680b901ae037409cc91b096e2cf206ec0d70172037425b82c31f6d03760f680b901ba00144b2893b03de049e4aa8d01056a1e3c49687c721762e0c4a440dd83da02e406b8b5b11b5035e06e80d70172171c0f680f18b42001448d8b3d162232442ef40dd936e035e2e380dd03de07b406b88da81bb48bc2d080b903da177c405878f07e102e60f68065017203740938139096212e40f7814701e21a2404c8b32828f226c58f9185057a2bea078c1bf01e22cc20a1cb5111362cca09cc1ef024e16842e380b90bbe20543b380dd000a2c442918b2b08fa0b1415e87e9163a2a7c58283b103024d4411780750e961b5c38386a50551049e4db80dd83de02e42e380dd089212e40f68065058606fc4f380f18baa1cbc646809881bb02e42e3922f01af0b0c4f940b983da02e448d40c984ca227a05cc1ef03da255415a9185125902662b4888480cb079c0324093a5e21e3c405855317b20c4a044c2111369011e371804680cb01940f7808901723032044d1730112019404c809303de2c8c91e93d7246502e65a280a3856a2e3204cc06501260b0c5a2409380ca07b44b6408980ca02240f789ea811301940f68a4911a901960f680650112024c0f78d1a812745cc00280930f1e202c38688c4811307b404494271101022603281ed07920224002870d10161e3c049d2f11276322c588406583da019404981ef137a233a049c06503da0f244de9284812326dc15a89ca80cb07b40f78065011345cc2794075869e483a032c1ef03da001438688150ece42ec4db89d713e62e0c16188cc808f0ccc3934013802602247ee80c8807f12e425988ea801b00dc8aa400585ba0014085800d0122019416e8005021600fc0068a81008e01a405c874110161e3c15a807514d2260ca0c826514c501d60fc82dd000a01a4085803f001a2a0403a403f801a0b74002810b012200fc2ce85a1008e003416e800502161a8c4c3403f85ba0034002810b007e02460f981f511f500fe16e800500d2153403282dd001a001408580b9007e0ad4535406585ba0034049403f85ba0014085800d00d2171c2ee880b0f1e07e438a400d85ba0014034854d00ca00fc16e8005017200342cf809103e6026415a82b712a5026648c82bd165102460068065007e0b7400280b905ea0ad4165400d80ca00fc16e800501720eec02380690b8e1cd42ee9223101605bc7c0800d074e07cc04c82b512a624f4443809081332434487891919c2264a006c2dd000a01a42e385dd10161e3c05c83bb244605ac404882d01ae0354032803f008e13c404c82b513e6090411d945100c2228c006409987760b744db8241047607240e588750019019616e800500d2153403240718f32446a032c2dd03ea00fc00280b900ca07e416582b711c101960fc82dd000a01a405c83bb2446059c1cf804703ea00fc278852300ca264c1a290db043901961dd922302de1cd44a380dd109e1a3a01fc2dd000a01a401f854d00c900fe16e8047013207cc038803f000a02e403485230b420b8415a81451351019616e8047013207cc038803f000a02e41dd84f100d2171c291882d0bba488c06a8809101605bc7be878f00ca0ad44ec860500c2028c1694065808e02640f9803f00ca26a204cc04700e20b7400280690172026415a8145007e0adc49e4099808e01c416e803f000a01a429180b903b6051401f82bd121901c6164804785ba001403485c70216011c093807101e204e404c81f3145904e616e8005021601a42e38047024e01c40fa80f1931225ec449898c80e3049c02382dd000a01a42918071027203c40f98a08827307cc9ff40f180e203c416e80050172049c02380690b8e17744058f8103e604e415a8148827326d44d887b1135501c6078812705ba00140348523017204e441c807082732c04a24407185ba001405c807101e307e416e8127079203c41b193fe824f011c16e8005021602e40938139028607cc9fd8982828704e409382dd000a042c47d413985ba00140858127008e3eea093c2dd000a011c09c81f3024e02e40a182b513e5050e023813903e626da09cc12705ba00140348523158a049c16e8005017204e42cd8143056a0adc4a741438272166c09382dd000a02e448a82bd164504e616e80050172049c038c73527a20b74002806900e202e2093c1f9024d04ce0b789e4824f07d409389672875049e16e80f1800a02e4034804703ea148c504873511b503761dd92230e6a) (ReplayFast.packedGroup 6 0x1724051859d02a20634279812701d106361c5817b8b3a0edc0574151814605420b0c0a300aa2cf2074c5df080e2baa05dc17b014703a42e481610b3a02ec04882c3000a06341c683b7080e028a0c6c2c3127505d62ce84b307ba15440ba880b0bb215d42b9847482eb1f7c3f6857682c302ec02a801100ca00140ba818d0b9202440b0906b1a2a417c0dd82c3103624ca0ddc38d17720cf49a3863e80c30edc2e48060831b07cc0c6417581760154008872d012205840ab8d1510f60ac20b0c091037601544e9800502ea05841618c5e837701540328091031b0b0c47540af8b8e02ba0bac2c3126505861db85c9071a287a05dc2c300aa001404884f3017606344b2859d0e8102ee03288f2815f153450f405582c22cac00881bd0176176c002806502c2486c02a80af2892332c2ee40bb800a0044048816112aa015405784f30e1e02ec39f8bf90b3e083a05dc0050122058402a80af09e651243a040af90163e045d69205183101560328011012205844aa921b00aa1f9c606873f12de2fea02ac065002202440b0895502ea486c4048f7d0b0e06f45bb80af0bb60014008809102c201944aa8175243620247be858716ee02bc1d792b70d1216fc0de8459098a01541f583ef03a102be1a584f3028a2f5c0dd815701560ac405d80af05820614568834f10aa0bf20ddc4f30a9a0ebc95b86dd0d1216fc606849f166d05d60328a6b02c300440b081bb03be05d439f896f1665077e0b08091123506ee0b08065147e1724109816102ea01940488a3f076e172400881bd075e06ec3e28f7d03be033429685d109e61c345a241bb8b9222ec00287e71615015622c805482eb058403288150ece28fc0b083b7037505860748091002200140b082c3037a08442ed83b7043a05d4423421d8e663222108c5c909e606342a687da82c30b0c00881bd043a176c07483b7012200141088f7d01d217241db81df019a02442798f7902ce35dc008821d02ae25dc4a482b1015602bc05d943f02c20ebc8df82390446120c95b909f10a1088e1d791e90cfe4dca10ec0e9012200140c6896d0b924e4c30841758ece05d20c6c8150ece0632108c7c502e906361db81758fd224ea0a4c2110e1903a6048806501d103861fb88570bfd02460f98011831a16840088175012100460329005031a16840ba8011019a038c11185c9043a0e1c070820303be20b43cd814904ca304210ec0050439088e0ba806514d508765d6821781263032070c72d085e033407180e104062fd4416420387762dda070c4c701be03841b48fd307da15a42738fce83c7131495841c99e923c842368e6e831b27cc0bac0650bae07fc00881750b9203341db81df1efa1f14071818d03771fa40a8418d876e0ad43f4840e82f7019451f41758376038c00840ab82f61ca2008c0650bae00440ff40a392ae287a030c33d111d0046008806113e61684048c065243612ec602878f1016177c2ee84b317f6101c2a68c1280c30194008921b0146136c05583871656018444d8091183101862d08bf50bba202c3c78061012a4c64064cc1917f6032460940ab802227ca048c4db07da10242db86890bc6123a008c011015601942fe81c9080e06340f18091042e2c1420780650bfa05d20f1c5ab170d072600880650bfa07242e4809104060ad40a881e31665076e2ab8bae839300440ddc06519c9004605580a30bae06ec03e856909be048435384070812456c86187a1002200643c88ad906ea1d143308d35221a1d44385873d0a2106ee05580a30bae134c21d86a722b6430c3288ccd00ba157c698846119c61e843a883d50d31047e5178a51022a2952055c0a3037607240ed821d10e2095420480ab249e139408f421d80ca17f410183870b92085e3c982170a9a0cf428c4217800a0ad458842038b9201942fe840f16fe078e19e8b9a83b706ec04841c980ca33940ddc0a3046640f421d8a4f0b0a047c66641498a86306426b854b17f502e60e180b8828f10bc61341418aae27f208fc56925a6102c7e940a3814630342a980a3023e172411180050bba202c3c78141174a27ac59188b30376025426d83d50df90506051811f0b92088c2ee880b0f1e27cc978800501462eb208fc065000a080c4c140a3823e051c0a480a302a20e3c2d083b70b920cf41b987e100fa05020a8c0051621028e0a480a302a105d619e8cb0814705d404980a3071e094a0bac38f0b420edc2e480050a32488c2ee832d02ce202c3c781c9025e06dc03d918282a305240028bc1000a154c1c785a1076e172428c92230bba0afc196816710161e3c0e4812f036e01ec55f4149941a17243f38149024f0edc093414780ca05d40a3411f80ca00142a1811f287605440f182030b921774405878f03b5080e526809314c9078e0a8811f0a8650ec03289830b921774405878f000a05e20edc1bb16464bc458341bb9a022bb45fe817782762e8a0a8c11f2876150c0bb85c9076e177440a87670fd2134c0a84177823e01940a3943b0a8601940b48093190229dc2ee88150f2e340451c4127902a1d9c3f4411f8a860194002811f0446486c2ee880b0f1e05e208fc11f0962150c0a881750b92049c2a1811f096205440ba81770343166c5064177876e172456a417580ca05a40498a8282d301944c741518a8601940a385c9029216840a841278b42)) (q (ReplayFast.packedGroup 6 0x47c02a40bb8ad235ec96984e50ded022601f80110122022405d81f50b92236c4508a06817700cc01c84d501120e6c2b4859f0ffa21143f880910e661d0406b408f80720044019874f09962722021ca07036a272a01cc03f0b9200cc0028091017600e44ad9237245e48cc3cb84b7108e010c615808f1f3a076a047c0010a9a051a021c033012200e405d803f0b9200444ad922f246648dc3c68f7d0dca12dc1d1874f12ce16e43a391ff16f21b9c920854d26260b042088adc807300fc05d8091000a00e42e488950b4224ec2ab87611f3900e601f85c9017622540488039011e25da01cc03f0b9202ec44a809112ee00fc2e480bb112a168404880110066019400283a30e9e259c2dc87470dba155c01c80c50bba23fc021880c8177024401f85c9002200cc0fa800501121ccc05d88d1139e22844fa87f901ad02ee044859f0e66024401f85c9002200cc0fa80050176202c7c0880113ad02ee2ef85dd097212cc2a580d711a5022600881f50112285c047c01106ae00cc00283a30e9e16e43a391ff0dce490432d86510ebd0226008809103ea049c46c82c1134100fe048803f0112023c00881f500ca2a0405d8135100221143b2923711e504d604480651515047e1c38838817700440fa8168811f004401981f500ca00144bf8a55023e131444d4089806600fc00883a30e9e16e43a391ff0dce49040938651087d00fe0328a75000a019400881f50122295c2ab808f007e2a040448a8a807f00441ab8091006607d403283a30e9e259c2dc83d3018e4f9c01f91ff1cfa39dc0d886b90175023e2ab800500ca00440fa81271502023a044c80101122112093c011000a0e8c3a7935e8113004401981f500ca2a043b287f10112177c2ee803f0a96035e1c3857880871d8c021408f94ae2a2c51586e11002195419f8842811315bc38a403380662d14019801101ae023c0fa85c9000a049c3f380930111023e00881f50022259c04880d70b3600cc063855302a2024c09a808f118d054600880051216023c39a840e827312dc91640f1936e04e407841358b92166c2ee880b0f1e4bc446387351349049e2e48b0f064a269a074c39502c1035e00881f500ca00cc0028a2f012625ea021c33f277100ce00881f50066004403280051506010c06b8a0d246e1e5c4238bc11f3a311a06bc9670b92283491784b71865010e048896d006700440fa80430066035c1c980e919e621143b29237035205a2074c0430066035c0498a1681af019400280d7073606a44bf86df2231035e0028a550b92154c4ea403380860014048806501d2035c67988450eca00cc2e492f10b1d00ce67988450eca00ca06bc8e30b92035a074c9390126236206bc8931271010e00881f501ae024402181350aa603a41c9801112ce031c3a7859b02c21cd404789c1032e049a047c74f07464a2c0d981af011d04d6021809101ae03a41c985530319010e04880d701d200444b380c70e9e10642cd806502a24f9465c8cbd0aa61b8c73e85650126261c430898b034e06cc0ce81b10b8e138459b8e4f1cc639446f3916307c204d419f804308ae1d5a0a8c09101ae03a40088967018e1d3c03288c305e24eac73e83230aca25c2074c01112ce031c3a783a30b36019400281510b9203a42a992330e6a27440ab840e81d3154c0744151818e001447193e514a2049e26584b71ced035e00881f50aa6019400280d7024e05448fa85250b9248cc24a89fa82a3049c06b859b0972112c0b485c902a2317450b4151800a224c4ea412781ae02440328005024e0e640a885c902c2125449c41518126238a093c065118617242c740d78b3602440088065000a049c0a88967018e035c919844b0b9229b206bc9670e9e0e8c4c289f501ae055e050928b036639f20a8c59b11a223a4498839902ad049e008859b012201943a78967018e05d409384b9089606ec25c859b0b921764405844b000a275c50386e3014205420ddd3e51a1a261a093c01112ce019400280e90726049c0c6c16111b505d64b3874f179a0ff20b0c59b02af04ec02a412791860bc4475813b02e903a606288ca81af26fc0f48768818b238c01c8932817750f428240a39dea3c2c27c8eb8812307e400840558b921aec2ee40398b921674491401181462cac0088005012202ec0ab80390a8601542e481270b3a03a405084b70bbe202c3ef854d01ae13ca02ac039002202ec0ab8091014601540328a6311ce028425b854d0aae11c42798a6114d20fd439680c5056100e600880bb02ae0014093859d01d2028425b85e110161f7c01c855f01af41ac68a858107b611bc22a88be8073049c07484b7014211c404880a300220014279803901ae2eaa074c0910146255205dc0a31996028c02a9397012201940028127017603a411286f902c6028425b84710bc229a4605880b061a3e0482b8b7505820f745678bf900fe1aa42b28e3701fa0f12074c127000a019400880a3012201549cb80bb2436101c2ee880b01d2303425b80a1175a1b8c82b83dd17f505461ee905681d31fb4497894f12961b8c25983dd0b46218c82b40bb814601549cb80650122049c00280bb14d62554186804d16ee1aa41608ad081774e5c05d85dd10161fb42798bfb181a03a45d641278146015460240e98dc619ba05dc5c70b92299a026c04d1825028e0b080910176) (q (ReplayFast.packedGroup 6 0x51436e89931291010e00f8043015e0354177801081ab24b44e5863d16ed02be0088043003e1dd41779279077601f43728f7d10120af44f9854d18b501f646d895500fa24ea021c01f008601a2049c169116901a6008817f03ea1dd405d840f170e2ddc2ce8059871602ba021c0430dca3df43e281b5003e00440bf81f524f22eec45d8c048087007c008817f03ea1dd493c896512aa24ec2ce838b0125007e00f804300d201644e5406980d2007c02193ff0e6a03549ff87350dca1e6c3c78a0d246e2d140058ff081ab15140b04069803e010c66d892d11b625dc16e8069077601aa021c01f0086065c0b48579273203542078b9702922e3206ac1b50ffe1cd2021c01f02d215e4607896d125a25dc00881490e1a15141dd83ab1276202c91181551f0205bc4a481f50ede33844aa401f8bae007c4b3804303fd026e2d081a0808705d400fc09b00221dd406a801f081e010c0748b8c803f00443ba943b003d03560088775013603540ed840e81ab50ec1dd8011075a1dd44b688db0a8a03a4911893b02de25241038907057225543a783bc8137170400885270c421b740b485c913a63fc42ee88150ece026c39a81d4813717244e981691fe2177440a8767116a02ec911816b105a07144b6896512aa217449680f1035204d406a83e101361e0409e41df857a29aa0eec1c301e5076e49280e911910756207813503ea2dda0e8c7f9127506ee1d2834905da0b3c9388ba081d3151407441a98e1a13842a284fe832f482c008418d8f1e34820bfc2f3002105d61eb801082d3002c00840918b3e02420b0c7750021051e0a3880a80d7167c0354157812a31d20a8c5bd0baa050e0f188a6823b0474509414191ee480c00d412786da129a091c70117ad047638089e4819b09544fe4059881e2e349968b96809b07e40088059009a175c08e4093876a02ba03ec3950b4202ba02cc1f90126016405d80cd024601f409380691759049e2d0854d0702306203ec04d0126033409180bb00fa01643f58341024e01a40a041278b4200442a683811796081c57a4123819a024c05d8059009a01f40918c19080e1fe460940cd812602ec026801100fa0eb434581270b222eb42078093009a137c0668141880e2f12066c0590b4200442a68741105a488c4058815019a059c3c7876702c1049e04980bb00b2013426f801100fa048c10b868b0b72075c31086ed154e355c9474123867a1faa049c1f9024e0164008812303da103c5358a5700d2153454585c70125049e0fc8011009a01f409181ed0b22295a091c04d03da29ac0f68059072a16842fe80af080e2a1a05ac17f0f8d024e1da82e68123171c221404d83f20134008809103da0a4c02c85a101ea024c5fd8a7518560e3c1db85c9103612545d980b503ba0e948f887210cc9024e00880910d16169a048c1f9009a01642d0809103da2fec53a8c2b0bfa206c1c08127176502460268059002207b45fd8a750bfa17242698091176601a4103854d1a5e2b6a048c5c9071e1684049833d015e308c9d38c270b7203341758620809b00442eb84d3009a09c4353843b242207e465383c104c22092026c1f90122013400884d303da01642d08557016e172405d882d070217740668c1910160e3c28c878f03960d0404a83d515e902de52b81430b8e01a2048c04d002202dc0f680590b42155c0a885c90bba202c40a8f810ece3e7409a8c18809b055c20780110d160eb405b84d303da01642d085d70aae05042e480bb244620b42ee8167019a202c40a878f0ece05846028bad0966024410392a315a201342b68ccd0692048a0b0c38f24c60ae49f6847d065a025414883d502420df41bb8ac900de08f20a0c1410021055e008868b016e134c0f680590b42155c0a885c901761774416880b102a03343c78767116604d404a8c0502423f940d8846882a3155c5358a7b06be04d20a3c35321e9050e5358a8b14ae17f4173414194d6295c15c8207145504d62fe87e880b307cc02c411d89a61a9c0718fd107821d143308ca680b307e44f98011026a05041db85c9023a01f420c80110286275c103805913460f8c1a08a170a421534139414382820edc08e8419071602bc139414183da263a08ec011023a04d62ce859f026902de3468fff016d04d65038547142d047600881ed131e04d408e827124220f043a2820713ad047600881ed131e04d4207811d13ad04d61db85c907160cf40a08372824f1534034411f8692014a08ec2b9040e268a05cc0b90fe503c62a28b3681af13141fb40c5a84e0e0a01cc5d5007102de26d80b68167150c05940bb876e080a04cc3a32515024629182e4811f259c08e408983822ab2042c40f16b101a616e806880cb00c421c8f850a0e0144195862d1686100202ac3ab203207542dd91ba807f0eb49a14039837e1f8a019c4b7245a49da008c0390122004401981f500ca28fc2e480f0806700fc0428055006600e459984c10285021604880330002021401f8882810b01540088033007220ac405896704ca2d4202ac039002207d41e48065000a02144d385c9007e0b2c4da87f9240a26cc42287f10bba155c20389ac807f259c0084039807e172401c80890122023c02a8283246501560478055012202244bb811512c90156048803f01120e642d08033007200440fa800512ce026434280bb025e) (ReplayFast.packedGroup 6 0x2da034c0050126254202cc03903ee055416e800b0e661cb40f382b100d2016403e82cf02be0d2455b407d800a00e40fb873303ce02243968059122e0e340484059807207dc04482dd001606f47c8805900f900e60fb803881d31b5c35287068197173c2cb40398072032c0f381f5000a2e74529816f0b961c045d49341061d032e002803903ea2ea40028039126e032c6d8403983ea002c01c87b901ab032400f82c3019b00145a7403980721b8400280c900720e5c0f391ef067a473c2d48c3a8197018400540c9800a305a056c22f262100e60f38005003e00e48c88c168073001400581bd075609c46268a8914b21a2c3d5827f25d2082c056803917d902de0028ca2815f00145e4409b80d60764049c0050722024647789450b960cdc14d4089800a076203ec00502aa25cc4b48207193e0ac2035c005195501a6002895103b22ea202cc059000a0764477877b128901660028b9d0ef6294a026c00525c9002e0fb800b008f00145ca400b83ee002c15e801f800a25d2008c74d0695002e00281f703ea305a002c00b002200149158011009a001400587a700b10046026806b00160044047801f008e2f2c034807c80d7007c0058011008e24ec5d6863d2456295a00fc047003e275a023c04700d315340344047809a011c035808900d2316c4048f7d0022024c03e8bef1aee0242049c08900d2316c40a87670ff230645c18bee811301a42e3801f13ca285c2cf85dd101220547be87671aee2e0c7da407d80161dd41d086cd18b501ae035800b008e004403483a100fa16841ca8c5b10161e3c7d388b3012a002c3db801f12ee1a34628407d80d2007c3fc8a16808f011c00580110b4201a462d880b0f1e22cc04a87aa808f011c00f88db00d20224404881500fa3df43b389e5170635dc4f981ef131d022603485c70022007c2ee870f0eba1a4c066407d80fa004400f88db003e002c16289a304164cf40eb8d2a80fb004400f82ef13e5011e023807d00d202bc3fc8c4680fb007c5068a17029201a202cc01f2009011e0b0801f0136171c2ee880b0f1e011c02c800b00220eb4138869300fa1e54459407d8022007c04d85c70bba20543b3800b01d622ec4c7404780fa01a400f809b0b8e02242ee8809101620347be878f0ec635dc0bc804703de2a0a03ec05900d2007c04d800b0a46171c2ee880b0f1e05e41d1801104e23e7c349923b25d2082c84f88a50df5016600f8169287601642bc85c70bba202c3c7807c812307bc545407d803e032c0a480e880d7007c00585d722e1016600f943b0016004403485c7016e177440a876700b201ac5c180890f5600d4162904d0e4a01f2044c01f13ca02bc5f4407d803e268c0578ae880b30044047800a808711648554033837a147a00fc033001600440f38069003e29ec0bf914d0d3a2a0c52b81491515007e019801103ce007c25b81f514d6010c545805916ae295a02cc09100d1010e019800b0022079c034859d0b8e007c25b85df03ea29ac40a8767075606f42e086210f5618bc05682c5007228ac52f82071706295a019c00b00221ee400f80430b3a0044034800b14e2274c0768033028a2f8a019c0330021010e005801100d2010c030805900fa05bc08d84b7058a2eec1038ae080b3010c02c806880c30eac030407d973e081c1628ac880b30edc02c403984e20f044458d2b0071010e00883ab0016010c030c6970d4e00e2021c06903ea30145eb84b71a5900e61e082151f5900ce34b85c104e20eac0de83c10112222c4cc81531a5608e40778c70803f013400f800b0022079c13883ab00d206f40008038803f07d4019801e8073002c49d88f3173205144a4403382d222d44aa81e702fe0e2c4b2817b11e5007e4b6895503ce166c1c5806111e5002e03480930b8e032406a807d0086007c2ea800b037e2e5c4e580110b3e00cc01c8b8681ab032400f8043002211cc00584a311f22dda064c04d001624b203ec0690086002c00f810b171a02bc4e54069809a058201cc4c50d1a035c0e792a7000200e2005c01f03de007c085804300160ed415e804d002201f43ba400b803e042c06a804d00221dd40a4800b00d21ccc02189f3181a1a3412a80c880fb0b7403e40e9809a1ccc0b485790b8e167c6198cdb0066283206ac04300d2007c08582dd002201343ba80d507920ed415e807c81ab007c0f78011003e11cc60c40698086007c08582dd002201a415e83b50792013403e8774816f25b446d80af831a4bc2034c04300d1024e0f7801e80d3013400887750b8e007c085806903de01344f99447180a168409c88b280d7171c02689f3181a511c09d8545038d01a60f789548087079c00fc04d003e292c0348043003e263c00f80110eea167c399854d0ff21d0405b814714ad01a600887750086007c479898f151601a453d896703bd01a634585a10b8e12dc15e809f0bbe29ac40582ef0e9e27dc3c78a830dba07342a2905714ae0f741f18a748087010c0e2801f057a3ed2021c8f3003f010c0088775003e103c3fc8b96803f01a400887750086007c3728f7d10121c3c0da801100d6167c3a0406b987a30ac346825480d300443ba804300d2103c3fc892a80d301a4021897700221dd41dd88db0ff201aa034c01f00d2024c00881f5003e010c17980af036a0af460240af875625dc4aa81d11026)))) (q (q (ReplayFast.packedGroup 6 0x207c035407d83de018e09e8141044e007c04480af04fe21a4108821500663e744228765070e49dc0b4404587460ef201fc74d029900d6168820e8067058418680f5008a02240a283ad0d1600cc01a874f05de023c4fb803f0dba0ddc1e9832d00c601f415d81c705620b8c0bf407d84720bb4042406382f60aec0ba4035861a03d40b0804500fa02240a280330d160eb414281790f5609c404a87a5266600d408792e9209a192c31083b10b320b9403182c502f5051606682c10319029e07a80a183ea042a03ec161061a03d44b38197061a0584022807d12ce44ba03ec96701ea11cc059404582c20c34022807d03ce06fc34485bd01ea11cc2628459263224840a8803728824db203ec30d01ea0584022896704050116175830d01ea01141aa835700f901b60b782b704250116186816105d60c4c0fa8045014203d4063808901321d3c731806d056e075c19981e8814303d40504045861a0584175831301120e8c3a783d306ee02640fa872d01ea0bbc16f868b062a0a442be857b0afe063c10593170df61e9482a933303a61b2c12291bb01120514022406d84720ccc0424045848e011403681b104d6029c0268ebb1df23b747868f130c721142036c0fd1c3101161238e8f1d363a5c7428e890c36013405385051bde0244359804500da3a649c590770c760c2c74340a78362029a189c0f504050bae18680f503de00e4279800b05d604f40f7828301ea01843988168861f135403f931a861b0584129c01d003d07460ef82c303d102de11582c303ad02ce05980b68143027c05081d08407022403e406b841e01ac0d48253061e16dc1868202862300e40ff430f811209e2186c39d0112144c97c81de8613181c28642518b6600720d0c73300b1032e2d884590195065e044810a8143028412880a5032d0286050809d03410c1e32192148607403ca2942ff99ae0bf6266803b133509b62d7826c85eb1d4414d91de85e71ccc14d8ee685e3021415e81de813f027c05089b6807307c401c82ea85db21a410b42eb83de032201cc1ed003e45cc01c42e983da007a173c089003d0b960ef81a9045621a410e42e18ea203aa0a8c47302a10b6e9948cc084f3077c0d4821d265a083a12fd013151a0ffa0bcc27904a6097c15c817885a71c045644261869218da12ac5b30c9d081637791d283bb09543ea41d9898616c445e877683031eec821415f837e0772072c5b12289035615d82c1008e023c0664093a5da073a03ec0d503fd0186064806105020cdc044826080c3032403080d500fa081419681ff01ca024a030c0c901120d040bc8181040e057c0304181811203241a0817903fe45d412f82b5040e0762072c3c1045e06049a8930f0e960b5c07291ed115a34aa035c06b02150b4610181cf022a06a213ad24f04e90b2631186290d9109963858751009a3b5208fc1f9019200740b081ed028207cc164813d023e011c15c82070319047e16483a5040e19941328001023d0b3641387710f590b2e361826923490b260f981f90235001600290a0840b001410242b1800a0b32154c0050a1d0076002801c854f00143a1429b800a310a149c00519290a160028330850700149914281800a4d0213cc0051ba909ce0028a5c84cb001486a4261800a251212fc0051251096e0028b0284af00145c94253800a2542128c00512c1093e00285588483001425f423b800a12f211cc00516d108ce00289e0846300145ce422b800a2f4a113c00517d908960028a7e844700145f2421d800a302210bc005171508560028c44842700145a34211800a3122107c0051829080e0028c0083d3001458641e3800a2efa0efc0051751076e0028bc683b3001448b41d7800a2c620eac005169907460028b38839f001459341cd800a2d020e3c005157507160028a9a837b001456641b5800a2bc20d4c00513dd06860028a02832f001446b418d800a2bca0bfc00515c905ee002899e82f300144814175800a271a0b7c005171d05ae0028b7282d3001461d4161800a31320aac0051851054e043810d2651052636386c508be301a0a3c01508c20fea0a2c00517da0ccc5e44141800a2a2209ec005142904ee00280f5006607dc0ec41399fca2d9c8db411b8236032209ac00514ba33d208dc1fb03da001400e80af142a00148f78cf5189902d69d983b70b5a0e3c24d863f016a1f12078c7c5093503be07780f0821707dc06a40f186123374788871b1ed103be36e880719ba3d643908f1281db001437f8c08816700147bb40a9815202cc0768cfb083e3ca2076c42b282103ae00286f90d21035601980d4816f0014593902512a1026e002820517520cfc5664061800a3ec40304093857a0cf4042409184be04040848dee80c30014030407d800a24dc19e895080c3254448b82b5125100ce0fa803280b3016457386e11571016636f86e3157900ce0fb800500661d4402c8271001622d434b87b900c21a9c9a0888918861be478d8359041231540a0837504ba0aa2019c0590d3a002c45a827107561a5c52c868b0d4e4ba4104862f18aa00cc37d86d3028101a615e80c880b3007c0648039800a44d2019c4071881002e0fa81e7000a00e40fb81d9000a00e40fb8059016e00cc005895111de01a41db82cf02be0d249668903062225a2019c00500b200e40fb83a7001609c40f380330136) (q (ReplayFast.packedGroup 6 0x2fa082c77300ba007c41a81f101c7101c05fc4a9094a4d3c0c840a783e607dc00f408d91ce230c47188f10fb233d2044c4330d85006600c8631007a00043b98077054a023414e8089237646a4328860f2132038c27680cb003d023600c80892376000401e8773027210d4001825d0c6219442f7848721a2039c84c4019800200f43b98139080e02240008631007a1afc3b98003027209748dd808d014e10d432885ef00ba434400c80df0252006a00cc001007a1dcc35f80030272097403b80892376029c868843500ba02fc00c86d509de1b4407740bf8356007a053c433090e145a046c0892376000401e8773027210cc35f808d095a041424386c2811b00f43b980891f96029c18b90f1237601dc0008139086610d4001825d00ba1afc00d808d184202fc0958cc4827714e429e843c817f021c14491050b62037c00f4089800200f43b9808902d2000401e8773027210d4001825d0c6219442f781b700060974000803d0ee604e421a808900ba1afc0f090d109c6141c2738191063e03ba044c0770b5e007c071803d00ee16bc00f805d1f9602ac67c4077800200f43b98139086610d4001825d0c6219442f780f5017e09f403b8405011204ec0a58171218e43420a5c08900ba00f403b8631080a000400187730ca217bc12e8139086a10cc07a80bf04fa04ec0a58fcb0156411c27285090c1e12b40db905b051a30820a5c773054a215c0b881b7029642620b8c1e121a216bc03181fe811301dc318803d080a00043b986510bde04e4219800304ba02fc13e80f5086a1afc6629251011220d40b882a5282a057442b851a82e3078480180011f9643c4610812b85f603ba053c2a106363f2a03bc0bf00ee16fc69c80a700ef000401e877302e2331404480cb000200f43b981390c6219442f784350006097403b80e7825604a203bc0010c6200f43b986510bde04e421980bf04fa017400d80e7000218c401e87730ca217bc09c8433017e09f402e801b011a05c46628089106a173c21a83ed0006097407a86bf02e601dc17c88ab05423f2c9b780ee82e7163400081b70a721b5487d80ee82e3000401e8773027218c405f86bf0ee619442f7843304fa05be2569112817f03d401e87730ca20174318800102de021c00d8171091202fc7ca90d109da12b442f40bf807a05bc0b8847b0912122c02e8087003603d400087730ca218c405f8d19198a41440828089025a07ac25684ed200619c20b8c0f520a604ec826416f8006097401e8773000218c432885ef027210cc0488435123e1afc0b780fd02121c8c751416f8006097401e8773000218c432885ef027210cc0488435123e1afc0b78723046d05be001825d007a1dcc00086310ca217bc09c8433012210d448f86bf02021c8c6fb416d820237aa0b4c50921a103ee07d943282bf380c0838dd8820b04ac86840f1a5c603c40828e4682af380c0808de8815302a4229808482ab0074173415184a216cc173414d83e6007a0a2c11f003d04fe36f86e11781043e342924f22d24d6207fce61020e3c0207dc10902063962078c0ff01f6376a06ac3dd010b03540428bfa815b15242d6839d0dbe43342708841108a1fbc3b284fb03960f6c4144085821e256c65b808502aa0b0c0a64085966604fc0aa8a75010a02b48bf89fd17660edc67a8c2a810b0554042813f14ea055407880010cba06ec5ee814522fe30aa0a2c3b701e2055423e83370f8e4ecc0a2414d83f6256a0a2c5031845050e8bf84d90d1205cc3a68c610b66173c0a14141898607648818181192504fe0f88154821f07ec0aa40f182aa07c461380d517f629d405689fd01e221cc5ee40f181aa2fec53a83b702aa07ec4ad8c27058a2b6c1a782bd16fe03c4851810e81e303545fd8c2714ea02b44fe815503f6256c1628adb069e03c419e8bb3059e16541a1820724e208341848b330902006c6b5827718563ab428f40f197f60edc15e8b7f021e3df4078410f9ae64c546cf40d583fa0552056c1f702a900361fe8403001a314a04fc57d148102762e68822812b027c4ff809d1669023e0e3817b104205fa042c1f713f901c62008c1f07fd01ae1e080ac80c7018c0fc801f00d603540b0406b83ea04f404280af00d607e400f8f9d108a1d94418877d02ae05a2035c1f900c6007c15d804680c7063404281f503f2007c03580af027a018c0b488310f2e211c3a78f9d02c1018e0fa81ef03f2018c03581f5010a043c09e80af072a023c02381ef028207e400f83cf06ae0e84104813f015605140b085ad012a01c40c2823519d20c8419380010c820b5c217870680e349cc0af86730bb61ce403887be812b02545de41458e9e01aa09fc06b03ea02143a78292821f16f42db8292812b0d5c0c28073046a0c9c19085050002082c36b837f0c8218d438386810cda14ea047c271011e257c2ca82092131023e0fa81f900f902160fc82e680d701840fa80f507420ef403e406183f2007a010c063003e008411981ef011208c4115828319ea00ca010c01f011200cc01086e1015d008603e801f00661ccc3a8808900c2018c035808f09e20214279870b009a3c740cd81a5035e06cc1ac82651d8a39147b2824702e205b4010854f21d61db43c1813f0b5a207c06440858ba6060c042408f8e6602241494085a11e138c50e87b520c23c6a035c7330b32) (ReplayFast.packedGroup 6 0x209450d8e2d01ae1ac40698069049a1b7c558407d80c6008403e8109099e3a84042810b1d3e3d84751407d80c600846fa84cf1be6029c0798df11ec237da036ce651cde0514736406b83fa018e05b80f500c607d403e406381ea0b9c05b806303ea011409e817302c24464066402181ea01ac2b58565001604f4035856b01ea0b9c057806b0ad615a407a8565001600842798033011a01b41628d0f02fe2a0c354827f0445023607a82e705e201b415e81751a1e085a036c1a91a1e0872010c0f500d6159400585690ad6018c010806d05ce011c15b808c8043023c07a806b0aca002c2b582e700c615a4010808d839a02344db408f80d615ac2b280f500c615e415383570131008616080f500d61594005856b05ce15a42a180210d5201140da81a1011d023668781e880d701ac2af80e901ea0b9c05f8063031e0d340fa8045053606440469119027906460ea82b70322095a022c74f0089064604c8160811b02340f4418f81d202fc0fa802181ea0082035c1b3017e03a40ce8063019a03d400582b7008e01f4160806b031905ce05786e102c103a60fe80be8017002c45a40bf816e02fc0d880e9036202dc2b185f10be6321434340b9879a02e2074c563036608fa073c3a501cd02fe05b81f70ace06c42f885f30bd246dc07a868726721344222914480b3016405f80e902e61b8c5654173a2fe396a074cab5058645fc54740bf80b20b1416080bf0dc645fc58340bf85820b148bf8b22816f03d40198202816702fc0ff405980b20b140b140758b9e410c896406b80d601d40748c9680d303d40b982bd058a2aaa019c1f10066011c0f78068806707c401940938e0204fc5f7403381ea0b9c05081ef01663644019922b016e074404982c3076633d44db4093812606a2059c1ef245602ca0c0c5af2252491c0c082f71585060626e8180830b07f400f4183814e38520c0c561007d05ee0bd88ed144a06041628a64830307f4112417b83f60892013c5af004d05e679a80a71ead05ce5b78ced129d05c620c865682d710641274169883209020b3c4190475053e20c83e8810b108c042414b884a02120a2c4210109050e25a808482731554042412d883e0212095c41d010904a61ef8084824310a4042410d8a9e0212085c42d01090416215808481e7109c04240558abe0152062c0c5287d00460088142816703d405940e786920812071d1690bdd037608688fc817f03d408540b984aa0552050c1f3014100ee01d8401080614243e840238722008c1e589c10f8e16a487440a788360212046c1cd265a26da044c1bd02d60acc0e740778552096c15c81c480ab138c02d908d02fa02e200cc41307e60d6c07940138382032a001c03d0c62000402e86510ee604e42f784330032004c7e5805502420224202800301564752001c0131f9633141678631007a02242028077003200043b98139086619442f78055024210d4001825d00ba1afc055819f00360c6c878827b07120abc0774089800200f43b981390866006431886510bde015409084350006097402e86bf092e122c36180e7095242ba03bc001007a1dcc09c8433003218c432885ef00aa04840098fcb086a000c02e86bf0c1e01dc0448497091213b42cb84a909161b0a044c25d007a18c42028089198a0794a0740898c6200f420284e500020a1c18c828b0db63084131887880ef1944318860f000200f43b98139086600642f780550242004c7e5805d0d7e163423d808b003612943618631007a1014242808921e244f202ac0131f96006403b8001007a1dcc09c84330ca2017435f8631003e173c02a8c93080a1b0c257858d0cd2183c16b846100360224878831d032a0a24110408985ae18c401e84050db6503c1318221224e0c6c14440558c62022402a8077003e173c01e883500021dcc09c84350032000c12e86bf094a229c9aa80ee8113015403b801f0b9e18c401e883500021dcc09c84350006097432885ef0c1a199c92480e703b9015603b801f0b9e18c401e883500021dcc32884050d3e183c27290f68027006403b8001007a1dcc09c8433086a000c31886510bde08bc04480bf080a01543338013003e20d42e78cfe802718c401e840503da0484242828f014e067c0ae86950c66004a02ac631007a00043b98139086601dc00c8089017e000c32885ef00aa0484242828f080e029c21987730ca217bc09081ed080a08bc21a801324a101560008631007a1dcc09c843300ee006404480bf086a1afc00f85cf00aa0a3c429405580324b3c03b801f0b9e18c401e883500021dcc09c84350866006404480bf080a000c117825d0ca2017400d84e70b2e19a4307840705b225c406e836b076250f482e8a6f044201547e9812d0a36059c457808d11b635cc3cd8fa712ed01560a7805481bb3f441568cc506de29ba05fc7730ca217bc02e848b024222e400f801b0b9e10f42768617192502260008631007a1afc3b981390006097403b8089086a19442f780a7017e088408288350b9e038c0db8129094a0372094c7730ca217bc21a81b70b9e129483240e3800218c401e86bf0ee604e4001822f011202fc1108105106a07c402e80e2820b01dc0a240bf800218c401e87730ca217bc001825d027210d403b80a70d7e0064117808905460a7c219805d040e22ac0db810503da048420380130912))) (q (ReplayFast.packedGroup 6 0x197c6778aa70189012604680a8808f00742b185d1031215043818411082600242f68001008614ec1ff845f08c2183c00d818b034618940474009803a02ac20980010012006c0e1846104d9002600e8009000202fc97b87050b5e06242b184e30ba2056c17e802d227e16240db88af069e465c0484009a5ee00742b184e3082616bc0228499000214ec0e18fd3227e3524004404583f6007201ac0cf012d00760c48035035e0074025804500de01ec02381a30232044c0c58159095647dc1bb823c808f06bc022807b0ba20b3c16a815908c2037c8f28c9b008d011600f803904050076022801d003e055401c80b2806b01240fc80770002157c01c81890a460c0404c81a7036607fc07a811f003a0364074809b059e017402f80dd006a14bc9c483710085026e37c82e10536026c7698e43048e0b3206ec12700020b3c02e91a72202017c1bc84e9008600d203bc03900ee03741a4834d069e02640ff811f0431037603b81890826174406e81b71fa6070c230804900024194269808880ef03740c48077036e04bc02480e9813204f400e81f901d2017c10e91d9041d03a609e82f301d609e419e81da80ef0d241a6834f0092047c00e82f501da2d4c03b40dd809207e406cc01d0ea1035e35886b706b649d204cc1f30131033e09080a71c41024604880cf1b0e042c63540cf824203cc6394091812231ba061c349059e000405f8563031209840fd85f5009e0c9c01f9388817f01742b185cd02ba138c28d826100ca44fa05dc4d3099e0122023c09b0ea2011c1e18e9c816f018c17440a1827a028409a82e481430a040ef81e304e64eca04cc1f705ce0282042cef31df6021470940979e4638b40428f428123360c0828d9a811f17d4054408d811a403c044408d8b5e16ec188408981123cc47a3812d1c7102260448f2702423892044c0a7010a38c202ec08903f602242d781890ac617ac2d8834904be023405481b70b06017404485af0312158c2f585b10692097c04680a903fa306c1679059234a081c062405d80ba06b2046c08902a216bc2b181890afa15ec2a08349059e068c9c4836b009e0442044c2e702a207e43a8865d0afe134c208841301121b1c3628d310c3e037c3bf86628113104c269815103f21d4468381890cba0d24044857b095a023484783270b86326c24b83d4811b104c20884d30cba054438185331aae0b2413a85c302ba2b4a044c5b503e60b9a043c077011101f615a804680d72d9415f818c80bf0b9c02f82b5057e011c5b2818c80bf033408f805e80d30374034405f816e007a025c1f90093018c00f404184b2042408287af235a05a2019c0fd020238ba014d00927b5008e16182c5153d004e011808d0025008e0318013080e132401080330052008c0d78ef1008204047594041835e008474a403381ea018c009840709e600cc02084c9009206bc07f804b020e3bc43918e7e80973bc43918f4c8093379471781031ce9010607a80630026101c27984c90042010408080331e89010607a8013080e13cc0198063002613240108eaf1e8a00a40838e7a80670b4c1628122805300a4043806303ee004c07a8033018216c434689211ec205ba019c063004233f426481f701ea02f402086b703b100a603180f503ee1342012c411021d008e01180630042004c0258101123e009432c808f01220d6416e81a502ae066c02f8033104a10dc0358e1b04020a54024807d0f021e0c3c284f5005246043e687fb0fae05ac0a780cf0bf208b4380861d02f638bc0c08e2c811f1c8438d8e2d21da38ba03ec021123e012c0cd81a506b2017c8568156804b247c080827d009608dc391871d01222b7c71640238046008448f4023804a012c6fb80230e460242011c023004b0094025882500d61a1c3588dfb05560a5c5594023865a0094025827d01ea37dc412806b0c7200cc0108063002607dc0cd81a50152017c1ac807d0e9a008c6fc861302e220643e68c651bfe0236203870a804719cc35680691bf60aac14b8aa514362ac405d802280fb1b1c364809f0592390430b86eb1a11009603e8091004a209406c402580960694010891f04fa194c56f8dfd0e260094343407d809609244128dec80d737b40808e0880bf05b4702404b80c62edc02f80fd0095017e02f85f30d0d01a6245808c8097017c48f81090d0e012c751871d0e2e3a9c5d88ea88097405c3588e8b0532092c559402580c6008448f86dd00d637dc6ff8de909ee0094385899b00d1009635892d68027442c03e801300422094047827d095a009402581091bbe03cc6f0404b9cda37740858e6e804b01ac01081070206389c704824d1c5638a4100872301f6066c0d283591c0a057c16e804b024a009484a87a30f06025c3aa408f81ea4652045c10101f201b203ec4cf00c5004e03e80f500c607dc26880f500fa022c03180210b62004c01b8921098633f4046c6b70151004e07a807d00c6008401980570b62022c04390550036130c000879d002613b42738c85082e02a430184fc811700ac899407d81ea01f4015918680fb018c03581f7004200cc03e810101fa03d42678c6b18da02343d2808b0152386c5db8a1b01a63fec321808f00d203545b682c51551023e83d84cc81171e9401b87e5018601d4045826c811b03f408084cf18d6173c07a85b1207a229c90f8cfd0022) (q (ReplayFast.packedGroup 6 0x2405380550df240e402d8ef680ab00940068207018e0152027c0a10346030c03f8009035e01f4047804f1de63c7c02dc13912860cdc4a74055814e03cc799846b1cd1013e03d803d013201fc06a88d508ca164c050804f018e24540528cd100d9013e03d807f0012250c050826704d6081c49a804f065e06144a7404f9dfa051477d403d84d601fc0a184650b2600940508055095a013c02d8469028a00f202dc07f00aa02842328593009e00e404c84ad0012016c03f814301423c7c13387231de5016e03d8465018e4ca4041933300fe050c03c8247025203540a28a831d420344069805b1dc2080431c82290f461d5410381651d7a0494098405b8d4e45aa027c099004a01fc232859302860154256807b03923c8475193332652031c06a808300722a0c02d804f1dc5016e06880a11e7e01fc00480990a460804790807904ce081c77e81651d7e06647649181060a04dc4ee4055804a1b0a01ec08b1d3d00363128027004a028401e800d201e49a403080370a6100f632186250cc6081c32186250cc61974357820d06aa028468984130902006c2308055036e045c02d803d0a75016e04e886b01ad01562098481015e14e42cb803d80c20222013c0250142036401f80270d6200f402a80c900b61bac31184e3013602bc321881680b7015401380a1007e00f404d84e3015e326402d84810fed015601380a1007e00f40ad8387236500f605080af018603340c9815d15864232013c0a1004e030c0d180a8804f025c050803f0c5a00f4013819900a20cac071403d814202bc0cd908d0c9a43b41a4905e804f025c316851509c6026c05080af036e061c0be853f00023fdc01e80550386009c2cb840d08c6183c3758003043d025e1c380c9019a02bc20984071fa600040a380e8804b025c35780a1012e068c07f80c3080e0092061c4e301f1009600484110ce6001c04b8199014200fc03b807d015e0094061809d189e1b1c35383c7143a1c2434a86d70511009604b8199014200fc0578025214a189c5f586f4804b19cc00380610822025c0cc80a10012014400081a3004a03bc29d870908c22dc492f406f80de05e4079812b1e5903fe04b81990ce618a4003902d01c74bd432680e2812f028401280af012e101c07f80910202138c000843d1fc904060508f2f239a2a54000813a81ff02bc35b80d901860d42001c00304dd021604280ff025a060a07fce1102423bd204bc0a101521adc2038088804b101c0cd81a5035e02840048097012202a401f80af004a026c97a84e30192185464c864d0dd631a48044025815202440578f2f1fe611e40124097814206bc05786b70d5603640618303011100d604b80351c6e04b479640fd81fa39cc0818e2c81fb04240838de2803b19349de80ee800b007400240e581ca001207dcfc90009009e013800481f344fc002407580ea0012076c66b0009016602c8004815b02b400240eb82820012008c01100090036006800480e301c4002403f807e0012074c2ff0009027604e80048197032c00240df8f7a001206ec859000903662ad8004819f1f3c00240cd899a0012064c99b0009031664980048187314c00240bf99fa001205bc777000902ce8bf8004815f173400240ab8ace0012050c5630009027e2e78004813716bc002408f83f60012046c56b0009021e3a6800480fb07f4002407783e20012035c4c30009018e2fa800480c317b4002405f8bd2001202ec5e7000901362d88004809304e45fe40478bca0012022c045008e38bc0958e3c808f052c0968f4c808b3cdc71181051e49010e2f98004808317c4002401f9fc2001603180610192018c00f811f000a0f24031801f008201ac0664005808a0f2405b80050082010c09e8cf500be02ba020c063003e047c02380410ba2018c1298751008a007c08f8049009a032403e80cc809b018c00f84d304a61a9c0a491e480930004031801f09a602dc0f98413085e028432e849707aa037c3bf404180c6094c3a8801f023e013438584d31eaa011c123807b00ba391423281f3009201040908f6d02363d9432f865b0ada503c9278b08808f018c023801e80bb018c00f824700f63914024812d020a3cf47b6804b9ff6003c898404982ce46b43d740478e8a021a022c0630619010e031814c803b16cc6694009803a133c023802f001200740fe80450ac617440218cfd0bee46dc0244043801200742b185d10bda0004025805d012202a402185971e5e1294361405d803a158c2e881890096150438184110bda1ac435b835d00b9012e02280390b1a13a402586b10d6e34c400c841100bb1894307404b803a00242b191b70151011e209804b0692062403b801d0ac6011c275801b013e13a406b808d03460174061408d803a158c04f8009236e023a03bc01d0ac6012c60d8009008a02048db91a50151017629b8126809700742b18047013e1d3402384eb003600742b1809f09d2012c06b92fe80970024023857d0b1a13ac00d801d00962164058936c8097002402383ff003a158c0048537015206bc37c80ee808f104c0259265008d012e00e85630ba206242a08703001207f40228cfd0bee0ffc02481a300960172037cf4b1e4605147a1405d8316104467786c923ba0312025c01d0ac601140fe8cfd0ba217dc00483ff0092068c0c58189082602042a087030822) (ReplayFast.packedGroup 6 0x1dc03e800114d6000c000807d0016001c0048005013203d4a238c050efa1e343cb8f7d108e446c6bb8b7717ae04547c38f9d16561b740738bac801301f404c800113e5000e000807d0132001400189f2800b001403e808d01da3062001c00500fa132c005889b015a3032000c005011a03b403b80050016001c04c84cb011a0b140008a2b00fe198400980a900060d540074001800a132c0468009065a000403f866100210006004832d0016001c1628099000100260058007058a0264006801300120d24000c001134500260058007058a01f40068013076e002404c805915ea1a6c4d14013800a132c046807f0cc20d3c008c00301510036004800500fa002c00380130cc201fc04684cb0152000c1aa83b70b96026400a8391027e18fc34d8132801301dc002807d0016001c04c84cb011a0024006807f0cc20c3c0548003065a0d3c1aa800f0e1600541c88010802b30e45f787b3179500463ec8011079600cc3e487c4801f1f644c78a8b19ea295a006c00b000e0b1403b8a2b000a01f4005800701320b140098023057a132c04689a3076e2acc57a8cf504e2019c55f8529074a147a000c07700fa002c00382bd058a008c0098a2b076e2acc57a8cf5157e0004029400b801201f404784f2800f023c006800712ca16a40078009001601f44aa88db00ee23cc16381151276081c48d4007800e003c0028661011a132c03f80a907b601f41878014801f001c4bb8017001e25942d48009001601dc46d890711e60b1c1a085cb076e02d200bc07d12a9003e03e8955001a001403b80090016132c46d88f3120e0edc44d8341276625b2006c977000f001404680ec800b02ec0078005035e002400680070152012400b8dad19b1005e34680b6800f190c00386b70d620b2a003c0bf00960222002c07d000a3f940078017000a027c0048ccd001a01342988c6708b202fc339867b0d6e001c000826f26aa01940774005802e0024007800d013e007c002801901520ca430586030c920c1c01681b88033023c2798ef1190a022400f808f003a09f44b2810d08d1005e007808f002e442c8ca80a8802f003c047800d00123d8401880911fca033c0478031002e3d842798001021a03bc38c91b100ba06dc121860b08b200a200bd0cf061200bc0db400d801e0024047800b001a005c026808f0f76410c07580bf00d20312006c009011e002c0068017811e1e9420b8ffb0c0645640548153005601d2006c077011e0024026868d016202f404f80df000200340e0801b00a2015c04886b1216900360728459013e005c0708b4280130024203800d00d6009c8db400d880e00240108ee88013028400480bb080e022403080bb004a00dc050803f00720084203808f01be01f400480a900020034358841108261be424080352072016432f803b003214e40cd90d1010a1c8448f4019815e0e142a0801901b500ee050808f082612040008009013214fc29d93d308c209f413482da804302ec013401180222e1200ac96d12aa25dc2a484e10b49004608e803d0245003e04681b10366010c02f80a1015601040088ccd007600843218ffb001e013c047800b0f4a321403e84f3033a01141938047002a3dd2027c0b315c6013c1104047808e1894331820704fa259448d8d1f0aba236a023d03902c6024c07880f70286016a022c0a1011e002c008808d015606c402081b3008600847fd87a5190a00ec02f81a721b229143a3876f008a1a1c81c404581fa336a010c011011a02840d880410366010c666808f00fa017c023819d0042193418490d90e0e2b5c306883d094a1b1a01dc011011a02840d880410366010c01d819d00fa023c005805501424524010c08d0076028466684f3064e01140108d1e80ab33342798ffb190a1e948948327002a3d5479e812d1c8900565c28d1f02862f7a008c05f008606cc02080a1011e002c04680ab002201549de8417002a003c84b80dd01821a340724055a36e4474072868d0f76105c7fd864d0829013e05c80fa806f01344904017816e032c01b84030c0e180c00b84ee807702ac0508cce805f027c01d402d8d8e0076016801d0d6e018c0218048805b018c012401d803a1cf402e806100c6010c339800100a2339c20b904304364ef46918007005a456c0178113040e44ca016c597005a03e423089b8803b023c04386b700c6010c024805119ce465413380090346105c28e801c80933f94054403d8fb21cc2018c03100a210e404040098012023c3bc4009801201fc0358027236e00940728009817602840d1807f00f201c40618009035e026403b807d009e00f402a8049001a3bfc5d88eb28093030c0248efb1d7a016c5fe817713d10126061804914b600fc03640558142068c03f807900e2030c027803d0012026403b807d011e00fc02a8049014e03cc52d806f00db04e4036406f8142030c0068207018e39a409c809480ab028403f804f007e068c03c8071018600f4012800900e606bc04c807700fa023c05780550cba0034103801b018e070c03784610c5e1b2437a8061204501be66f86c3095a47da02ac6f900aa058c52d805b014601b661889ff19ea2ed202dc33d155d0156135806e809f009405081a300fe01e403880c3035e026403e808f12ca013c01f805508d2031c10386f920723cb42338f5c80ab028401f89650186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37945 : (runProg 6 (evenMask 217) (s37945,get4 s37945 0) p37945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h24 h60 h63 h64 h76 h80 h82 h99 h103 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s37945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5159,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1761 u97 97),Z5720,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2505 49),(R Z6747 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z190,Z4399,Z190,Z190⟩,⟨(R u24 Z1099 24),Z5296,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1963,Z6020,Z1963,Z1963⟩,⟨Z2770,Z7029,Z2770,Z2770⟩⟩,⟨⟨(R u24 Z363 24),Z4792,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1360,Z5425,Z1360,Z1360⟩,⟨Z2160,Z6218,Z2160,Z2160⟩,⟨(R u60 Z3009 60),Z7710,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z544 76),Z5061,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1495 93),Z5552,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),(R Z6568 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 (R Z934 u81 81) 82),Z5197,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1832,Z5768,Z1832,Z1832⟩,⟨(R u113 Z2550 113),Z6845,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z263,Z4535,Z263,Z263⟩,⟨Z1191,Z5327,Z1191,Z1191⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6074,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u120 Z2817 120),Z7145,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4816,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1407,Z5455,Z1407,Z1407⟩,⟨Z2188,Z6288,Z2188,Z2188⟩,⟨(R u60 Z3068 60),Z7742,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u76 Z601 76),Z5086,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1528 93),Z5598,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),Z6636,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z985 u81 81),Z5224,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u99 Z1852 99),(R (R Z5842 u63 63) u127 127),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 Z2603 113),Z6876,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z294,(R (R Z4731 u63 63) u127 127),Z294,Z294⟩,⟨(R u24 Z1213 24),Z5352,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u103 Z2057 103),Z6106,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7277 u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z482 u12 12),Z4840,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u60 Z1431 60),Z5489,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2238,(R Z6446 u64 64),Z2238,Z2238⟩,⟨Z3198,Z7798,Z3198,Z3198⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5106,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2365 109),Z6680,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3596⟩⟩,⟨⟨⟨Z160,Z4121,Z160,Z160⟩,⟨(R u82 Z1019 82),Z5258,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5980,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2673 120),Z6990,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u103 Z333 103),Z4770,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1329 u18 18),(R (R Z5389 u63 63) u127 127),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u45 Z2084 45),Z6154,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2959 60),Z7605,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z503,Z4871,Z503,Z503⟩,⟨(R u29 Z1472 29),Z5522,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2273,Z6540,Z2273,Z2273⟩,⟨Z3331,Z7830,Z3331,Z3331⟩⟩,⟨⟨(R u80 Z755 80),Z5133,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1730,Z5678,Z1730,Z1730⟩,⟨(R (R Z2460 u16 16) u64 64),Z6725,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z921 82),Z5172,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5733,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2511 113),Z6810,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4451,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u82 Z1128 82),(R (R Z5306 u63 63) u127 127),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1968,(R Z6028 u64 64),Z1968,Z1968⟩,⟨(R u120 Z2774 120),Z7096,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u24 Z372 24),Z4799,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1370,Z5434,Z1370,Z1370⟩,⟨Z2171,Z6252,Z2171,Z2171⟩,⟨(R (R Z3047 u124 124) u127 127),Z7714,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z548 76),Z5066,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1499 93),Z5566,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),Z6608,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z959,Z5206,Z959,Z959⟩,⟨Z1836,(R (R Z5782 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u113 Z2554 113),Z6857,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z276,(R (R Z4587 u63 63) u127 127),Z276,Z276⟩,⟨(R Z1196 u88 88),Z5331,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6082,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u103 Z2829 103),Z7150,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4821,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,Z5462,Z1411,Z1411⟩,⟨(R Z2211 u35 35),Z6412,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7748,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z605 76),Z5090,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1533 93),Z5603,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),Z6648,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z994 24),Z5230,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1856,(R (R Z5856 u63 63) u127 127),Z1856,Z1856⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6893,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z298,Z4754,Z298,Z298⟩,⟨(R (R u24 Z1226 24) u56 56),(R (R Z5362 u63 63) u127 127),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R u103 Z2061 103),Z6126,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7371,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4848 u63 63) u127 127),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1442 76),Z5497,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u60 Z2245 60),Z6502,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3208,Z7803,Z3208,Z3208⟩⟩,⟨⟨(R Z694 u16 16),Z5113,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1606,(R (R Z5646 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u45 Z2386 45),Z6692,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3616⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4231,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u82 Z1030 82),Z5266,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1937,Z5992,Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6995,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4774,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1337,(R (R Z5402 u63 63) u127 127),Z1337,Z1337⟩,⟨(R u109 Z2121 109),Z6162,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z7612,Z2979,Z2979⟩⟩,⟨⟨Z524,Z4884,Z524,Z524⟩,⟨(R u29 Z1483 29),Z5527,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u76 Z2283 76),Z6544,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3341,Z7840,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z806 80),Z5139,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1736,(R (R Z5692 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u80 Z2474 80),Z6731,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z925 82),Z5181,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5741,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2522,Z6829,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4509 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1145 u88 88),Z5315,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1973,Z6038,Z1973,Z1973⟩,⟨Z2778,Z7120,Z2778,Z2778⟩⟩,⟨⟨Z383,Z4803,Z383,Z383⟩,⟨Z1388,(R (R Z5442 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2179,Z6264,Z2179,Z2179⟩,⟨(R u60 Z3054 60),Z7720,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z564,Z5073,Z564,Z564⟩,⟨(R u29 Z1504 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),Z6618,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z968,Z5210,Z968,Z968⟩,⟨Z1844,Z5800,Z1844,Z1844⟩,⟨(R u113 (R u82 Z2558 82) 113),(R Z6862 u64 64),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨Z283,Z4613,Z283,Z283⟩,⟨Z1200,Z5338,Z1200,Z1200⟩,⟨Z2030,Z6090,Z2030,Z2030⟩,⟨(R u120 Z2871 120),(R Z7157 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z465,Z4828,Z465,Z465⟩,⟨Z1415,Z5471,Z1415,Z1415⟩,⟨(R u99 Z2220 99),Z6426,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7753 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z5095,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1553,Z5615,Z1553,Z1553⟩,⟨(R u109 Z2357 109),Z6658,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4003,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z998,Z5238,Z998,Z998⟩,⟨Z1862,Z5956,Z1862,Z1862⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6931 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z305,Z4758,Z305,Z305⟩,⟨(R u93 Z1286 93),(R (R Z5372 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2065 103),Z6138,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u113 Z2927 113),Z7390,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z495,Z4854,Z495,Z495⟩,⟨Z1450,(R (R Z5508 u63 63) u127 127),Z1450,Z1450⟩,⟨Z2253,Z6512,Z2253,Z2253⟩,⟨(R (R Z3313 u124 124) u127 127),Z7810,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u80 Z712 80),Z5118,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u80 Z1651 80),Z5656,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6704,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3632⟩⟩,⟨⟨⟨Z173,(R (R Z4311 u63 63) u127 127),Z173,Z173⟩,⟨(R u93 Z1070 93),Z5271,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,Z6004,Z1948,Z1948⟩,⟨Z2731,Z7011,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z346 103),Z4782,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u82 Z1344 82),Z5410,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2136,Z6192,Z2136,Z2136⟩,⟨Z2991,Z7625,Z2991,Z2991⟩⟩,⟨⟨Z532,(R (R Z4893 u63 63) u127 127),Z532,Z532⟩,⟨(R u93 Z1487 93),Z5536,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),Z6552,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3355,Z7846,Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5146,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1751,Z5708,Z1751,Z1751⟩,⟨(R u80 Z2479 80),Z6738,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 (R Z930 u81 81) 82),Z5193,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1818,(R (R Z5752 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u49 Z2527 49),(R Z6838 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z255,Z4519,Z255,Z255⟩,⟨(R u24 Z1158 24),Z5320,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6060,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7124,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u80 Z390 80),Z4811,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1401,Z5449,Z1401,Z1401⟩,⟨Z2184,Z6274,Z2184,Z2184⟩,⟨(R u60 Z3061 60),Z7730,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5078,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1508 29),Z5588,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,(R Z6626 u64 64),Z2329,Z2329⟩,Z3460⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3868,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z979,Z5215,Z979,Z979⟩,⟨(R u99 Z1848 99),Z5809,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u49 Z2579 49),(R Z6868 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z290,Z4685,Z290,Z290⟩,⟨(R u24 Z1206 24),Z5345,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2048,(R Z6097 u64 64),Z2048,Z2048⟩,⟨(R u120 Z2878 120),Z7241,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z477,Z4836,Z477,Z477⟩,⟨(R u60 Z1422 60),Z5476,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u99 Z2230 99),Z6434,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z3182 u64 64),(R Z7758 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5102,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),Z5623,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),(R Z6672 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4031,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1008 24),Z5247,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5964,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2660 120),Z6984,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z321,Z4766,Z321,Z321⟩,⟨(R u93 Z1299 93),Z5380,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2070 120),Z6146,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2939 113),Z7581,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4866,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1461 u124 124),Z5516,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2264 u12 12),Z6520,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3321,Z7821,Z3321,Z3321⟩⟩,⟨⟨(R Z745 u16 16),Z5127,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5666,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2456 u64 64),Z6714,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3639⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4367 u63 63) u127 127),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1083 93),Z5279,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1956,Z6012,Z1956,Z1956⟩,⟨(R u120 Z2762 120),Z7017,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u24 Z356 24),Z4787,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u82 Z1350 82),Z5420,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2156,Z6210,Z2156,Z2156⟩,⟨(R Z2995 u124 124),Z7695,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z539 76),Z5057,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1491 93),Z5542,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),Z6560,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3375⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5151,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1756,Z5715,Z1756,Z1756⟩,⟨(R u49 Z2490 49),Z6743,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5160,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1762 u97 97),Z5723,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2506 113),Z6756,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,(R (R Z4417 u63 63) u127 127),Z194,Z194⟩,⟨Z1105,(R (R Z5297 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1965,Z6022,Z1965,Z1965⟩,⟨(R u120 Z2771 120),(R Z7036 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u24 Z365 24),Z4794,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1363,Z5426,Z1363,Z1363⟩,⟨Z2162,Z6220,Z2162,Z2162⟩,⟨Z3041,(R Z7711 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z545 76),Z5062,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1496 93),Z5553,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),Z6602,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,Z5199,Z941,Z941⟩,⟨Z1833,(R (R Z5773 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u113 Z2551 113),Z6846,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z264,Z4545,Z264,Z264⟩,⟨Z1192,Z5328,Z1192,Z1192⟩,⟨(R u103 Z2012 103),Z6076,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7146,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z406,Z4817,Z406,Z406⟩,⟨Z1408,Z5457,Z1408,Z1408⟩,⟨Z2189,Z6406,Z2189,Z2189⟩,⟨(R u60 Z3072 60),Z7745,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5087 u63 63) u127 127),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1530 93),Z5599,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2334 45),Z6638,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z986 u81 81),Z5225,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u99 Z1853 99),Z5845,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6882 u64 64),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z295,Z4751,Z295,Z295⟩,⟨(R u24 Z1215 24),Z5353,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 Z2058 103),Z6108,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7285,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4842,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1434 u12 12),Z5492,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2242,(R Z6448 u64 64),Z2242,Z2242⟩,⟨Z3205,Z7800,Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5108,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),Z5638,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2381,Z6682,Z2381,Z2381⟩,Z3613⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4187 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1024,Z5259,Z1024,Z1024⟩,⟨(R u109 Z1917 109),Z5986,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2678 u124 124),(R Z6991 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u103 Z336 103),Z4771,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1330,Z5397,Z1330,Z1330⟩,⟨(R u109 Z2110 109),Z6156,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2962 60),Z7606,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z504,Z4874,Z504,Z504⟩,⟨(R u29 Z1473 29),Z5523,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u76 Z2275 76),Z6541,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3333,(R Z7831 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z758 80),Z5136,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1733,(R (R Z5679 u63 63) u127 127),Z1733,Z1733⟩,⟨(R (R Z2461 u16 16) u64 64),Z6728,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3759,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z922 82),Z5176,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5736,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2512 113),Z6811,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4467 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1138 82),(R (R Z5312 u63 63) u127 127),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1969,Z6030,Z1969,Z1969⟩,⟨(R u120 Z2775 120),Z7099,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4800,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1380,Z5436,Z1380,Z1380⟩,⟨Z2173,Z6254,Z2173,Z2173⟩,⟨(R (R Z3048 u124 124) u127 127),Z7715,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z554,Z5067,Z554,Z554⟩,⟨(R u29 Z1501 29),Z5567,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z6610,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z960,(R (R Z5207 u63 63) u127 127),Z960,Z960⟩,⟨Z1837,(R (R Z5788 u63 63) u127 127),Z1837,Z1837⟩,⟨(R u113 (R u82 Z2555 82) 113),Z6859,(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩⟩,⟨⟨Z277,Z4593,Z277,Z277⟩,⟨(R Z1197 u88 88),Z5333,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6084,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u120 Z2867 120),(R Z7151 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4824,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R (R Z5463 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2212,Z6418,Z2212,Z2212⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7749,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z606 76),Z5091,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1534 93),Z5606,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),(R Z6652 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3983,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z995 24),(R (R Z5234 u63 63) u127 127),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1858,(R (R Z5862 u63 63) u127 127),Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6894,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z299,Z4755,Z299,Z299⟩,⟨Z1254,Z5366,Z1254,Z1254⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6128,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨Z2893,(R Z7376 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z489 76),Z4849,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1444,(R (R Z5498 u63 63) u127 127),Z1444,Z1444⟩,⟨Z2247,Z6504,Z2247,Z2247⟩,⟨Z3209,Z7805,Z3209,Z3209⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5114 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5652 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2395 45),Z6694,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3618⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4235,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u82 Z1031 82),(R (R Z5267 u63 63) u127 127),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1940,Z5998,Z1940,Z1940⟩,⟨(R u113 Z2714 113),(R Z7000 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z343,Z4775,Z343,Z343⟩,⟨(R u82 Z1341 82),Z5403,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨(R u109 Z2122 109),(R Z6168 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,Z7614,Z2982,Z2982⟩⟩,⟨⟨Z525,Z4887,Z525,Z525⟩,⟨(R u93 Z1484 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u76 Z2286 76),Z6546,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3351,(R Z7841 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z807 80),Z5141,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1737,(R (R Z5697 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u80 Z2476 80),Z6732,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z926 82),(R (R Z5182 u63 63) u127 127),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5742 u63 63) u127 127),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2523 49),Z6831,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,(R (R Z4511 u63 63) u127 127),Z244,Z244⟩,⟨Z1148,Z5316,Z1148,Z1148⟩,⟨Z1974,Z6050,Z1974,Z1974⟩,⟨Z2780,Z7121,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z384 80),Z4804,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1394,Z5443,Z1394,Z1394⟩,⟨Z2180,Z6268,Z2180,Z2180⟩,⟨(R u60 Z3055 60),Z7721,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5074,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1505 29),Z5579,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z6620,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,Z5211,Z969,Z969⟩,⟨(R u99 Z1845 99),(R (R Z5801 u63 63) u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2575,Z6863,Z2575,Z2575⟩⟩,⟨⟨Z285,(R (R Z4619 u63 63) u127 127),Z285,Z285⟩,⟨(R u24 Z1202 24),(R (R Z5339 u63 63) u127 127),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2041,Z6092,Z2041,Z2041⟩,⟨(R u120 Z2872 120),Z7161,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z466,Z4829,Z466,Z466⟩,⟨(R u60 Z1417 60),(R (R Z5472 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u99 Z2223 99),Z6428,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3158,Z7754,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z5096,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5616 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2358 109),Z6660,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4007,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z999,Z5242,Z999,Z999⟩,⟨Z1870,Z5958,Z1870,Z1870⟩,⟨Z2628,Z6960,Z2628,Z2628⟩⟩,⟨⟨Z308,Z4759,Z308,Z308⟩,⟨(R u93 Z1287 93),Z5373,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6140,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u113 Z2928 113),(R Z7396 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4857,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1451 76),Z5509,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u60 Z2254 60),Z6514,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3317,(R Z7816 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z715,Z5121,Z715,Z715⟩,⟨(R Z1654 u88 88),Z5658,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2421 109),(R Z6706 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4347,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1076 93),Z5275,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1949,Z6006,Z1949,Z1949⟩,⟨Z2734,Z7013,Z2734,Z2734⟩⟩,⟨⟨Z347,(R (R Z4783 u63 63) u127 127),Z347,Z347⟩,⟨(R u82 Z1347 82),(R (R Z5411 u63 63) u127 127),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2150,Z6194,Z2150,Z2150⟩,⟨Z2992,Z7689,Z2992,Z2992⟩⟩,⟨⟨(R Z533 u12 12),Z4896,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1488 93),Z5537,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2302 45),Z6554,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3357,(R Z7848 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R Z5147 u63 63) u127 127),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1752,Z5710,Z1752,Z1752⟩,⟨(R u80 Z2480 80),Z6740,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3794,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u82 (R Z931 u81 81) 82),Z5194,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1829,Z5754,Z1829,Z1829⟩,⟨(R u49 Z2528 49),Z6840,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z256,Z4527,Z256,Z256⟩,⟨Z1167,Z5322,Z1167,Z1167⟩,⟨(R u103 Z2007 103),Z6062,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),Z7126,(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z392,(R (R Z4812 u63 63) u127 127),Z392,Z392⟩,⟨Z1403,Z5452,Z1403,Z1403⟩,⟨Z2185,Z6276,Z2185,Z2185⟩,⟨(R u60 Z3062 60),(R Z7731 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5079,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1509 29),Z5589,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6630,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,Z5216,Z980,Z980⟩,⟨(R u99 Z1849 99),(R (R Z5810 u63 63) u127 127),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u49 Z2588 49),Z6871,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z291,Z4687,Z291,Z291⟩,⟨(R u24 Z1207 24),Z5347,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6098 u64 64),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 Z2880 120),Z7246,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z478,(R (R Z4837 u63 63) u127 127),Z478,Z478⟩,⟨Z1424,Z5479,Z1424,Z1424⟩,⟨(R u99 Z2232 99),Z6436,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3183,Z7761,Z3183,Z3183⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5103,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),(R (R Z5624 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),Z6674,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4041,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1009,Z5249,Z1009,Z1009⟩,⟨(R u109 Z1905 109),Z5966,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2661 120),Z6985,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4767 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1304 u81 81),(R (R Z5381 u63 63) u127 127),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u120 Z2072 120),Z6148,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2942,Z7582,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4867 u63 63) u127 127),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1468 29),Z5519,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2269,Z6524,Z2269,Z2269⟩,⟨Z3323,(R Z7822 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z746 u16 16),Z5129,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1712,Z5670,Z1712,Z1712⟩,⟨(R Z2457 u16 16),Z6720,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3641⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4381,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u93 Z1088 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1957,Z6014,Z1957,Z1957⟩,⟨(R u120 Z2763 120),Z7020,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z357,Z4788,Z357,Z357⟩,⟨(R u82 Z1351 82),Z5421,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2157,Z6212,Z2157,Z2157⟩,⟨(R Z2996 u124 124),Z7705,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z541 76),Z5058,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1492 93),Z5544,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z6562,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3382⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5155,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1758,(R (R Z5716 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u49 Z2491 49),Z6744,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5163,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1763 u97 97),(R (R Z5724 u63 63) u127 127),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2507 113),Z6771,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4419 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1111 24),Z5301,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1966,Z6024,Z1966,Z1966⟩,⟨(R u120 Z2772 120),Z7042,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z366,Z4797,Z366,Z366⟩,⟨Z1368,(R (R Z5430 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2164,Z6242,Z2164,Z2164⟩,⟨Z3045,Z7712,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z546 76),Z5063,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1497 93),Z5557,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z6604,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z957,Z5201,Z957,Z957⟩,⟨Z1834,Z5777,Z1834,Z1834⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z6847 u64 64),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩,⟨⟨Z267,(R (R Z4551 u63 63) u127 127),Z267,Z267⟩,⟨Z1193,Z5329,Z1193,Z1193⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6078,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u120 Z2820 120),Z7148,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4819,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,Z5458,Z1409,Z1409⟩,⟨Z2199,Z6408,Z2199,Z2199⟩,⟨(R (R u60 Z3073 60) u64 64),Z7746,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5088,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1531 93),Z5601,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z6640,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z988 u81 81),Z5226,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u99 Z1854 99),(R (R Z5846 u63 63) u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2605 113),(R Z6883 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z296,Z4752,Z296,Z296⟩,⟨(R u24 Z1218 24),Z5358,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6118,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7292 u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R Z485 u12 12),Z4844,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1440,(R (R Z5493 u63 63) u127 127),Z1440,Z1440⟩,⟨Z2243,Z6494,Z2243,Z2243⟩,⟨Z3206,Z7801,Z3206,Z3206⟩⟩,⟨⟨Z671,Z5109,Z671,Z671⟩,⟨(R u93 Z1593 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2382,Z6684,Z2382,Z2382⟩,Z3614⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4211,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1025,Z5261,Z1025,Z1025⟩,⟨Z1924,Z5988,Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6993,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z340,Z4772,Z340,Z340⟩,⟨(R Z1333 u18 18),Z5398,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u109 Z2115 109),Z6158,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,Z7608,Z2965,Z2965⟩⟩,⟨⟨Z510,(R (R Z4875 u63 63) u127 127),Z510,Z510⟩,⟨(R u29 Z1475 29),Z5525,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u76 Z2277 76),Z6542,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3337,(R Z7832 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z776,(R (R Z5137 u63 63) u127 127),Z776,Z776⟩,⟨Z1734,Z5688,Z1734,Z1734⟩,⟨(R u80 Z2468 80),Z6729,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z923 82),(R (R Z5177 u63 63) u127 127),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u99 Z1799 99),(R (R Z5737 u63 63) u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2515 113),Z6812,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4469,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1139 82),Z5313,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1971,Z6034,Z1971,Z1971⟩,⟨(R u120 Z2776 120),Z7101,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z380,Z4801,Z380,Z380⟩,⟨Z1382,Z5438,Z1382,Z1382⟩,⟨Z2176,Z6256,Z2176,Z2176⟩,⟨(R (R Z3050 u124 124) u127 127),Z7716,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z555,Z5071,Z555,Z555⟩,⟨(R u29 Z1502 29),(R (R Z5571 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z6614,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z962,Z5208,Z962,Z962⟩,⟨Z1838,Z5796,Z1838,Z1838⟩,⟨(R u113 Z2556 113),Z6860,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z281,Z4599,Z281,Z281⟩,⟨(R Z1198 u88 88),Z5334,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6086,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u120 Z2868 120),Z7152,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z455,(R (R Z4825 u63 63) u127 127),Z455,Z455⟩,⟨Z1413,Z5464,Z1413,Z1413⟩,⟨(R u99 Z2217 99),Z6422,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7751,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z607 76),Z5092,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1535 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),Z6654,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3989,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z996 24),Z5236,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1859,(R (R Z5868 u63 63) u127 127),Z1859,Z1859⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6900 u64 64),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z300,Z4756,Z300,Z300⟩,⟨(R u29 Z1255 29),Z5368,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2063 103),Z6130,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u49 Z2895 49),Z7381,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z491,Z4850,Z491,Z491⟩,⟨(R u76 Z1445 76),Z5501,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u60 Z2248 60),Z6508,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u120 Z3304 120),Z7806,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z696,Z5116,Z696,Z696⟩,⟨(R u80 Z1638 80),Z5653,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2409 109),Z6696,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3619⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4251 u63 63) u127 127),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1035,Z5268,Z1035,Z1035⟩,⟨Z1943,Z6000,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z7009,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4777,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u82 Z1342 82),Z5406,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨(R u109 Z2128 109),Z6182,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2989,(R Z7617 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z528,(R (R Z4888 u63 63) u127 127),Z528,Z528⟩,⟨(R u93 Z1485 93),Z5533,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2289 u124 124),Z6548,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3352,(R Z7842 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5142,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1749,(R (R Z5701 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u80 Z2477 80),Z6735,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z927 82),(R (R Z5186 u63 63) u127 127),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5745,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u49 Z2524 49),Z6832,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z4515,Z247,Z247⟩,⟨(R u24 Z1154 24),Z5317,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1975,Z6052,Z1975,Z1975⟩,⟨Z2785,Z7122,Z2785,Z2785⟩⟩,⟨⟨Z386,Z4806,Z386,Z386⟩,⟨Z1395,Z5444,Z1395,Z1395⟩,⟨Z2182,Z6270,Z2182,Z2182⟩,⟨(R u60 Z3056 60),(R Z7722 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z593 76),Z5076,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1506 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6622,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3861,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z970,Z5212,Z970,Z970⟩,⟨(R u99 Z1846 99),Z5805,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u49 Z2576 49),Z6864,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z286,Z4651,Z286,Z286⟩,⟨(R u24 Z1203 24),Z5341,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2043,Z6094,Z2043,Z2043⟩,⟨(R u120 Z2874 120),Z7165,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z469,Z4831,Z469,Z469⟩,⟨Z1418,Z5474,Z1418,Z1418⟩,⟨(R u99 Z2224 99),Z6430,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R Z3179 u64 64),Z7756,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u76 Z611 76),Z5100,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1555 29),Z5618,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),Z6664,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1006 24),Z5245,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1871,Z5960,Z1871,Z1871⟩,⟨(R u60 Z2648 60),Z6963,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z314,Z4761,Z314,Z314⟩,⟨(R u93 Z1292 93),Z5375,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 Z2068 120),Z6142,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2933 113),(R Z7397 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4858 u63 63) u127 127),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1453 76),Z5512,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u60 Z2256 60),Z6516,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3319,(R Z7817 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z722,Z5125,Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5661,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6710 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4361,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1077 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1951,Z6008,Z1951,Z1951⟩,⟨Z2754,Z7014,Z2754,Z2754⟩⟩,⟨⟨Z353,Z4784,Z353,Z353⟩,⟨(R u82 Z1348 82),(R (R Z5417 u63 63) u127 127),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2151,Z6196,Z2151,Z2151⟩,⟨(R Z2993 u124 124),Z7690,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4897 u63 63) u127 127),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1489 93),Z5540,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),Z6556,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3359,(R Z7852 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5148,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1753,Z5711,Z1753,Z1753⟩,⟨(R u80 Z2481 80),Z6741,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨Z35,Z3795,Z35,Z35⟩,⟨(R u82 (R Z932 u81 81) 82),Z5195,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1830,Z5759,Z1830,Z1830⟩,⟨(R u49 Z2530 49),Z6841,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z261,Z4529,Z261,Z261⟩,⟨Z1186,Z5325,Z1186,Z1186⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6070,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),(R Z7127 u64 64),(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R u80 Z394 80),Z4814,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1404,(R (R Z5453 u63 63) u127 127),Z1404,Z1404⟩,⟨Z2186,Z6280,Z2186,Z2186⟩,⟨(R u60 Z3066 60),(R Z7732 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z5081,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨(R u29 Z1510 29),Z5593,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),Z6632,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3874,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z983 u81 81),Z5220,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u99 Z1850 99),(R (R Z5816 u63 63) u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u49 Z2590 49),Z6872,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z292,(R (R Z4691 u63 63) u127 127),Z292,Z292⟩,⟨(R u24 Z1209 24),Z5350,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z6099 u64 64),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 Z2883 120),Z7265,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z480 u12 12),Z4838,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u60 Z1426 60),(R (R Z5480 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u99 Z2233 99),Z6440,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3195,(R Z7768 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5104,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1580 93),Z5632,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),Z6676,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4045 u63 63) u127 127),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u82 Z1017 82),Z5253,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u109 Z1906 109),Z5968,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2666 120),Z6986,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z329,Z4768,Z329,Z329⟩,⟨Z1307,Z5384,Z1307,Z1307⟩,⟨(R u120 Z2073 120),Z6150,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2946,Z7586,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z501 76),Z4869,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1469 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2270,Z6528,Z2270,Z2270⟩,⟨Z3325,Z7824,Z3325,Z3325⟩⟩,⟨⟨(R Z747 u16 16),Z5131,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1723,(R (R Z5671 u63 63) u127 127),Z1723,Z1723⟩,⟨(R (R Z2458 u16 16) u64 64),Z6723,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3656⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4385,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1091 u81 81),Z5292,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1961,Z6016,Z1961,Z1961⟩,⟨(R u120 Z2764 120),(R Z7021 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u24 Z359 24),Z4789,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u82 Z1353 82),Z5422,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2158,Z6214,Z2158,Z2158⟩,⟨(R Z2998 u124 124),Z7706,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z542 76),Z5059,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1493 93),Z5545,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6564,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3385⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5156 u63 63) u127 127),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1759 u97 97),Z5718,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2495 49),Z6745,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z920 82),(R (R Z5164 u63 63) u127 127),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5732,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2508 113),Z6807,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4447,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z1127 82),(R (R Z5302 u63 63) u127 127),(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z1967,(R Z6026 u64 64),Z1967,Z1967⟩,⟨(R u120 Z2773 120),Z7057,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4798 u63 63) u127 127),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1369,Z5432,Z1369,Z1369⟩,⟨Z2170,Z6244,Z2170,Z2170⟩,⟨(R (R Z3046 u124 124) u127 127),Z7713,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z547 76),Z5064,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1498 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),Z6606,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,Z5202,Z958,Z958⟩,⟨Z1835,(R (R Z5778 u63 63) u127 127),Z1835,Z1835⟩,⟨(R u113 Z2553 113),Z6856,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z270,Z4567,Z270,Z270⟩,⟨(R Z1195 u88 88),Z5330,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6080,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7149,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4820,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z5459,Z1410,Z1410⟩,⟨(R Z2210 u35 35),Z6410,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7747 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z5089,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u93 Z1532 93),Z5602,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z6644,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,Z5229,Z989,Z989⟩,⟨Z1855,(R (R Z5852 u63 63) u127 127),Z1855,Z1855⟩,⟨(R u113 Z2612 113),Z6890,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z297,Z4753,Z297,Z297⟩,⟨(R (R u24 Z1224 24) u56 56),Z5361,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u103 Z2060 103),Z6120,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7370,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u76 Z486 76),Z4847,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1441,Z5494,Z1441,Z1441⟩,⟨Z2244,Z6496,Z2244,Z2244⟩,⟨Z3207,(R Z7802 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z693 u16 16),Z5110,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1604 u127 127),Z5645,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2383 45),Z6690,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3615⟩⟩,⟨⟨⟨Z164,Z4227,Z164,Z164⟩,⟨(R u82 Z1029 82),Z5262,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1936,Z5990,Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6994,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4773,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u82 Z1335 82),Z5401,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R u109 Z2116 109),Z6160,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,(R Z7611 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z512,Z4883,Z512,Z512⟩,⟨(R u29 Z1476 29),Z5526,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u76 Z2281 76),Z6543,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3339,Z7835,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5138,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1735,Z5691,Z1735,Z1735⟩,⟨(R u80 Z2471 80),(R Z6730 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z924 82),Z5178,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u99 Z1800 99),Z5738,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6817 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4491,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1140 82),Z5314,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1972,Z6036,Z1972,Z1972⟩,⟨Z2777,Z7118,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z381 80),Z4802,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1383,Z5441,Z1383,Z1383⟩,⟨Z2177,Z6262,Z2177,Z2177⟩,⟨(R Z3051 u127 127),(R Z7717 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z557,(R (R Z5072 u63 63) u127 127),Z557,Z557⟩,⟨(R u29 Z1503 29),Z5572,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),Z6616,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3830,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z967,Z5209,Z967,Z967⟩,⟨(R Z1840 u35 35),Z5797,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6861,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨Z282,Z4603,Z282,Z282⟩,⟨(R Z1199 u88 88),Z5335,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2027 103),Z6088,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2869 120),Z7156,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z459,Z4827,Z459,Z459⟩,⟨Z1414,Z5466,Z1414,Z1414⟩,⟨Z2218,Z6424,Z2218,Z2218⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7752,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5093,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1536 93),Z5608,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2356 109),Z6656,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4001,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z997,Z5237,Z997,Z997⟩,⟨Z1861,Z5954,Z1861,Z1861⟩,⟨(R u113 Z2616 113),(R Z6916 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z302,Z4757,Z302,Z302⟩,⟨(R u93 Z1281 93),Z5371,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6132,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u113 Z2921 113),(R Z7382 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z492,Z4852,Z492,Z492⟩,⟨(R u76 Z1447 76),(R (R Z5502 u63 63) u127 127),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u60 Z2250 60),Z6510,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u120 Z3305 120),(R Z7807 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u80 Z708 80),Z5117,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u80 Z1642 80),Z5654,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6698 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4309 u63 63) u127 127),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1040 u88 88),Z5270,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1946,Z6002,Z1946,Z1946⟩,⟨(R u113 Z2720 113),Z7010,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4779,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1343,(R (R Z5407 u63 63) u127 127),Z1343,Z1343⟩,⟨(R Z2133 u97 97),Z6184,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2990,(R Z7622 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z531,Z4892,Z531,Z531⟩,⟨(R u93 Z1486 93),Z5535,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z6550,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3353,Z7844,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5143,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1750,(R (R Z5707 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2478,Z6737,Z2478,Z2478⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z929 82),(R (R Z5192 u63 63) u127 127),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z5746 u63 63) u127 127),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u49 Z2525 49),Z6833,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z249,Z4517,Z249,Z249⟩,⟨(R u24 Z1155 24),Z5318,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1976,Z6058,Z1976,Z1976⟩,⟨Z2787,Z7123,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z388 80),Z4808,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1400,Z5445,Z1400,Z1400⟩,⟨Z2183,Z6272,Z2183,Z2183⟩,⟨(R u60 Z3060 60),Z7725,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z594 76),Z5077,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1507 29),(R (R Z5586 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z6624,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,Z5213,Z971,Z971⟩,⟨(R u99 Z1847 99),(R (R Z5806 u63 63) u127 127),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u49 Z2577 49),Z6866,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z289,(R (R Z4671 u63 63) u127 127),Z289,Z289⟩,⟨(R u24 Z1204 24),Z5342,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2045,Z6096,Z2045,Z2045⟩,⟨(R u120 Z2877 120),(R Z7171 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z476,Z4833,Z476,Z476⟩,⟨(R u60 Z1420 60),Z5475,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u99 Z2229 99),Z6432,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z3181 u64 64),Z7757,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z5101 u63 63) u127 127),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1556 29),Z5619,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),Z6668,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4027,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1007 24),(R (R Z5246 u63 63) u127 127),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u45 Z1880 45),Z5962,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2651 u56 56),Z6982,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z317,Z4763,Z317,Z317⟩,⟨(R u93 Z1293 93),Z5376,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2069,Z6144,Z2069,Z2069⟩,⟨(R u113 Z2934 113),Z7580,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4861,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1456 76),Z5515,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u60 Z2259 60),Z6518,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3320,Z7820,Z3320,Z3320⟩⟩,⟨⟨Z724,(R (R Z5126 u63 63) u127 127),Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5662 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z6713,Z2435,Z2435⟩,Z3637⟩⟩,⟨⟨⟨Z179,(R (R Z4365 u63 63) u127 127),Z179,Z179⟩,⟨(R u93 Z1082 93),Z5278,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1954,Z6010,Z1954,Z1954⟩,⟨(R Z2757 u56 56),(R Z7015 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z354,Z4785,Z354,Z354⟩,⟨Z1349,Z5419,Z1349,Z1349⟩,⟨Z2152,Z6202,Z2152,Z2152⟩,⟨(R Z2994 u124 124),Z7694,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4903 u63 63) u127 127),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z6558,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3373⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5150,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1755,Z5712,Z1755,Z1755⟩,⟨Z2482,Z6742,Z2482,Z2482⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 (R Z933 u81 81) 82),Z5196,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1831,(R (R Z5760 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u113 Z2549 113),Z6842,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z262,Z4531,Z262,Z262⟩,⟨Z1187,(R (R Z5326 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6072,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7129,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u80 Z397 80),Z4815,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1406,Z5454,Z1406,Z1406⟩,⟨Z2187,Z6284,Z2187,Z2187⟩,⟨(R u60 Z3067 60),Z7741,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z600 76),Z5083,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1527 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),Z6634,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3467⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R Z984 u81 81),(R (R Z5221 u63 63) u127 127),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u99 Z1851 99),Z5841,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2602 113),(R Z6873 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z293,(R (R Z4707 u63 63) u127 127),Z293,Z293⟩,⟨(R u24 Z1212 24),(R (R Z5351 u63 63) u127 127),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2056 u56 56),Z6104,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2887 120),Z7266,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z481 u12 12),Z4839,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u60 Z1428 60),Z5488,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u99 Z2235 99),Z6444,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3196,Z7797,Z3196,Z3196⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5105,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),Z5633,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),Z6678,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3591⟩⟩,⟨⟨⟨Z141,(R (R Z4047 u63 63) u127 127),Z141,Z141⟩,⟨(R u82 Z1018 82),(R (R Z5257 u63 63) u127 127),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5978,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2667 120),Z6988,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u103 Z330 103),Z4769,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1323,Z5388,Z1323,Z1323⟩,⟨(R u120 Z2075 120),Z6152,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u60 Z2958 60),(R Z7587 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z502,Z4870,Z502,Z502⟩,⟨(R u29 Z1471 29),Z5521,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u76 Z2272 76),Z6538,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3327,Z7825,Z3327,Z3327⟩⟩,⟨⟨(R Z748 u16 16),Z5132,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1725,Z5674,Z1725,Z1725⟩,⟨(R (R Z2459 u16 16) u64 64),Z6724,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3672⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4395,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1095,Z5293,Z1095,Z1095⟩,⟨Z1962,Z6018,Z1962,Z1962⟩,⟨Z2768,Z7025,Z2768,Z2768⟩⟩,⟨⟨Z360,Z4790,Z360,Z360⟩,⟨Z1356,Z5424,Z1356,Z1356⟩,⟨Z2159,Z6216,Z2159,Z2159⟩,⟨Z2999,Z7709,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z543 76),Z5060,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1494 93),(R (R Z5550 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),(R Z6566 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3395⟩,⟨⟨(R u80 Z827 80),Z5158,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R Z1760 u97 97),Z5719,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2497 49),Z6746,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37945 ok37945)
