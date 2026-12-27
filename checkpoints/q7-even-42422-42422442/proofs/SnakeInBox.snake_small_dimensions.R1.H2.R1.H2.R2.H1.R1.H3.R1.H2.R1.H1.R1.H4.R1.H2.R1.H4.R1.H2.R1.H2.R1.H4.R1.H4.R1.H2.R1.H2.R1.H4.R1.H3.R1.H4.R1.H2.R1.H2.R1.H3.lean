import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s21619 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144031966183538774) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953460909) (lf 100063075008566) (lf 12953460909) (lf 12953460909)) (node (lf 118211661586583) (lf 7231799298206673846292) (lf 118211661586583) (lf 118211661586583)) (lf 3457327)) (node (node (lf 1171471) (lf 918839882200645648) (lf 1171471) (lf 1171471)) (node (lf 1515703) (lf 1144031961552699476) (lf 1515703) (lf 1515703)) (node (lf 1827031) (lf 9076770944255903072278) (lf 1827031) (lf 1827031)) (lf 3539297)) (node (node (lf 1261056275651919880) (lf 1134993975838146590) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953575601) (lf 1130522267014070342) (lf 12953575601) (lf 12953575601)) (node (lf 16040943791) (lf 9002902928456405270596) (lf 16040943791) (lf 16040943791)) (lf 963859941058854942)) (node (node (lf 11611234443) (lf 8265006131814288850990) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 9002893888271801679880) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1139548161054703836) (lf 107215269199936))) (node (node (node (lf 1089541) (lf 139651063988336) (lf 1089541) (lf 1089541)) (node (lf 31339638464533) (lf 1144019866924679232) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332425) (lf 8781478922788425629716) (lf 53332287332425) (lf 53332287332425)) (lf 3211577)) (node (node (lf 26939175837705) (lf 7516880912) (lf 26939175837705) (lf 26939175837705)) (node (lf 1564843) (lf 1144052852273938544) (lf 1564843) (lf 1564843)) (node (lf 827427) (lf 9002947946860493013028) (lf 827427) (lf 827427)) (lf 3187075)) (node (node (lf 10551960982613777399822) (lf 8264952087519248678956) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 112163408068740) (lf 7674485120582419595272) (lf 112163408068740) (lf 112163408068740)) (node (lf 9224480056519836713138) (lf 8707836089169320017990) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008900885470511148)) (node (node (lf 130303739125901) (lf 1144009971320127534) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845455) (lf 9076770936559321677832) (lf 16040845455) (lf 16040845455)) (lf 8523751489) (lf 1144019869408149568))) (node (node (node (lf 2617368583) (lf 963864884028997648) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424645268) (lf 1008911877164236864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584825608356753915930) (lf 7674593214670058078230) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211591)) (node (node (lf 5704687637) (lf 9371720695450234617886) (lf 5704687637) (lf 5704687637)) (node (lf 16980123837) (lf 792714906532446228) (lf 16980123837) (lf 16980123837)) (node (lf 7449927719) (lf 7674728336952530599984) (lf 7449927719) (lf 7449927719)) (lf 105557613084688)) (node (node (lf 1351717) (lf 8265060173910305767468) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 7305586267904576503816) (lf 44535120453641) (lf 44535120453641)) (lf 13798732086115580952630) (lf 95665028358190)) (node (node (lf 61026049777679) (lf 9298023803242437673012) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843385361) (lf 9002803818478277361676) (lf 62127843385361) (lf 62127843385361)) (lf 3293449) (lf 963882476215304259))) (node (node (node (lf 4899086345) (lf 918833285130780688) (lf 4899086345) (lf 4899086345)) (node (lf 7010591510958326464662) (lf 1144052852273938504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 7305793441184017317910) (lf 15101305037) (lf 15101305037)) (lf 3473749)) (node (node (lf 963857191810515078) (lf 7527136360068471586846) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341871) (lf 1130504673351368752) (lf 8523341871) (lf 8523341871)) (node (lf 68726792429613) (lf 7674728341350577111096) (lf 68726792429613) (lf 68726792429613)) (lf 138546787147792)) (node (node (lf 819750800901554310) (lf 7084360467899201519662) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162629) (lf 8707655911099364409352) (lf 59928820162629) (lf 59928820162629)) (lf 2007225) (lf 1144021519816441908)) (node (node (lf 8781505959233624260750) (lf 9372080995515052818484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974708232082422267924) (lf 6789194530728616263694) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3522847) (lf 13087146068)))) (node (node (node (node (lf 1335429) (lf 123158389456992) (lf 1335429) (lf 1335429)) (node (lf 3557187603) (lf 1008906379606097974) (lf 3557187603) (lf 3557187603)) (node (lf 8191327264458147414166) (lf 9002686729286012026900) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375413)) (node (node (lf 11745222795) (lf 105560632983568) (lf 11745222795) (lf 11745222795)) (node (lf 1581241) (lf 138546787516500) (lf 1581241) (lf 1581241)) (node (lf 1826975) (lf 7305703376888051138596) (lf 1826975) (lf 1826975)) (lf 3539307)) (node (node (lf 253979) (lf 9371909846634584522782) (lf 253979) (lf 253979)) (node (lf 565315) (lf 5239505895649074839560) (lf 565315) (lf 565315)) (node (lf 7584211025) (lf 8781587035567761784900) (lf 7584211025) (lf 7584211025)) (lf 1008895937332641822)) (node (node (lf 8633859947400709554314) (lf 1008901980485648430) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027415695) (lf 8707754990291166740488) (lf 14027415695) (lf 14027415695)) (lf 8523800687) (lf 963875884313002048))) (node (node (node (lf 2483134469) (lf 819741997224149008) (lf 2483134469) (lf 2483134469)) (node (lf 93089501971846011145191444) (lf 918839884616663104) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101272279) (lf 7674737328758622568468) (lf 15101272279) (lf 15101272279)) (lf 3506491)) (node (node (lf 10035244958226898321416) (lf 117655261069328) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 2056363) (lf 1130504670667014152) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 7231916401692590342182) (lf 1925315) (lf 1925315)) (lf 3416479)) (node (node (lf 12819095695) (lf 819749697698054188) (lf 12819095695) (lf 12819095695)) (node (lf 1630279) (lf 5534689829625983565832) (lf 1630279) (lf 1630279)) (node (lf 13724936101522781798484) (lf 8707836094666878156880) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 1135001675037114412)) (node (node (lf 6936768500368374268044) (lf 9371909855430677545006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071978771065159822) (lf 6493920523659648335884) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 8389402689) (lf 10939433032))) (node (node (node (lf 4765048839) (lf 1144008871808172048) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508519) (lf 1144019866925006912) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827027) (lf 7305703369191469744150) (lf 1827027) (lf 1827027)) (lf 3375433)) (node (node (lf 1237015) (lf 7084360459103108497438) (lf 1237015) (lf 1237015)) (node (lf 1548461) (lf 828744803063103510) (lf 1548461) (lf 1548461)) (node (lf 1925227) (lf 9002893910262034235440) (lf 1925227) (lf 1925227)) (lf 112161125400592)) (node (node (lf 11611185285) (lf 94565516869676) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 8781325793804024987656) (lf 48933166948361) (lf 48933166948361)) (lf 17114783959) (lf 864790095440904244)) (node (node (lf 91277957943850287122137102) (lf 918833287546896436) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 8707691942095406694412) (lf 1728595) (lf 1728595)) (lf 3440913) (lf 112157702848579))) (node (node (node (lf 9597722763) (lf 98963563118608) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651826838) (lf 1144026463994544204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810637) (lf 8781532967083465801750) (lf 1810637) (lf 1810637)) (lf 3490135)) (node (node (lf 7896026205551422750854) (lf 9298023791147809767454) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575583) (lf 1130533260654116912) (lf 12953575583) (lf 12953575583)) (node (lf 139104127393965) (lf 7674737348549831868472) (lf 139104127393965) (lf 139104127393965)) (lf 878297595452440606)) (node (node (lf 1515687) (lf 9297969756748374245422) (lf 1515687) (lf 1515687)) (node (lf 59928551661581) (lf 7231952413996934955016) (lf 59928551661581) (lf 59928551661581)) (lf 1024123) (lf 100060390514742)) (node (node (lf 62125695688749) (lf 7896071254737473241142) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 8707691943194918322190) (lf 48934106488855) (lf 48934106488855)) (lf 3309861) (lf 139648916504660)))) (node (node (node (node (lf 1335431) (lf 1144037461594194016) (lf 1335431) (lf 1335431)) (node (lf 16308936883) (lf 1144014369366868022) (lf 16308936883) (lf 16308936883)) (node (lf 9076798001593970114710) (lf 6789194534027151147028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3506485)) (node (node (lf 11745353871) (lf 123151745351696) (lf 11745353871) (lf 11745353871)) (node (lf 1007679) (lf 9298167937122211463254) (lf 1007679) (lf 1007679)) (node (lf 15101321433) (lf 9002803831672416895012) (lf 15101321433) (lf 15101321433)) (lf 3482023)) (node (node (lf 1810581) (lf 1134993975838375966) (lf 1810581) (lf 1810581)) (node (lf 1614019) (lf 6789032397843495747592) (lf 1614019) (lf 1614019)) (node (lf 13577312605488510795824) (lf 8781623064364780814404) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 86868935335966)) (node (node (lf 26941055082509) (lf 7896125293534955274286) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845521) (lf 7969930263337716285448) (lf 16040845521) (lf 16040845521)) (lf 1148555360443678910) (lf 1008911876090257472))) (node (node (node (lf 13221568645) (lf 1008893184392282128) (lf 13221568645) (lf 13221568645)) (node (lf 134702322573461) (lf 1008911876090396736) (lf 134702322573461) (lf 134702322573461)) (node (lf 761883) (lf 8781623037976501747732) (lf 761883) (lf 761883)) (lf 3408193)) (node (node (lf 10134659219) (lf 1135030259721961488) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 972852292208517128) (lf 4362575917) (lf 4362575917)) (node (lf 1597603) (lf 9076770953051996094502) (lf 1597603) (lf 1597603)) (lf 3506559)) (node (node (lf 1843393) (lf 864785692092792876) (lf 1843393) (lf 1843393)) (node (lf 98531217821732469624815622) (lf 7969660047360073564168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16980549813) (lf 95668450951214)) (node (node (lf 8707709974640019669132) (lf 1135002771931398190) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 6493992581253686394892) (lf 53331750395977) (lf 53331750395977)) (lf 3293443) (lf 10939662408))) (node (node (node (lf 13355786375) (lf 95663149137936) (lf 13355786375) (lf 13355786375)) (node (lf 93694038668630720082395158) (lf 7516880968) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056395) (lf 9002803823975835500566) (lf 2056395) (lf 2056395)) (lf 3391821)) (node (node (lf 3691175943) (lf 9371756724247253647390) (lf 3691175943) (lf 3691175943)) (node (lf 4362592311) (lf 792723697592205339) (lf 4362592311) (lf 4362592311)) (node (lf 15906726091) (lf 8707755012281399296048) (lf 15906726091) (lf 15906726091)) (lf 117660831105040)) (node (node (lf 30239724199943) (lf 9298122878036193493036) (lf 30239724199943) (lf 30239724199943)) (node (lf 12101460473106039078920) (lf 7674584199774221926408) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 140204310192311) (lf 98966985932852)) (node (node (lf 131403519221903) (lf 1144013269855010868) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309182611) (lf 7969885229540465754124) (lf 16309182611) (lf 16309182611)) (lf 3408153) (lf 1144026463994478659))) (node (node (node (lf 24740152582155) (lf 918834384642424848) (lf 24740152582155) (lf 24740152582155)) (node (lf 4362543159) (lf 1008918474234003532) (lf 4362543159) (lf 4362543159)) (node (lf 8523620447) (lf 7969885235038023893014) (lf 8523620447) (lf 8523620447)) (lf 3440987)) (node (node (lf 3825393673) (lf 1144001175227007006) (lf 3825393673) (lf 3825393673)) (node (lf 17114325175) (lf 1130512370469748792) (lf 17114325175) (lf 17114325175)) (node (lf 138554371571884) (lf 8707800052675719594040) (lf 138554371571884) (lf 138554371571884)) (lf 864780749256523806)) (node (node (lf 1351817) (lf 8264961095818015064110) (lf 1351817) (lf 1351817)) (node (lf 130305886871749) (lf 8707691939896383438856) (lf 130305886871749) (lf 130305886871749)) (lf 2089211) (lf 100063074869302)) (node (node (lf 35737416605713) (lf 1008906378532159542) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511432038939215151126) (lf 7674728318260832927758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309863) (lf 1008923970718318659)))) (node (node (node (node (lf 1597579) (lf 138546787516483) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 963875879145504832) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 8707655917696434176020) (lf 5973401685) (lf 5973401685)) (lf 3424567)) (node (node (lf 44531361898509) (lf 112157702848528) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548467) (lf 9372081014206750490710) (lf 1548467) (lf 1548467)) (node (lf 15101272273) (lf 7674737337554715590692) (lf 15101272273) (lf 15101272273)) (lf 3277175)) (node (node (lf 1302559) (lf 8264925065921484406828) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 7969624018563054534664) (lf 1613893) (lf 1613893)) (node (lf 16443662515) (lf 8707800060372300988486) (lf 16443662515) (lf 16443662515)) (lf 1135014319085289502)) (node (node (lf 90671650296583557193433100) (lf 9371864819434403758126) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13624729743) (lf 9076734907762302648328) (lf 13624729743) (lf 13624729743)) (lf 8523849841) (lf 107215269527616))) (node (node (node (lf 13221798021) (lf 783720896249823248) (lf 13221798021) (lf 13221798021)) (node (lf 6936804533563976614036) (lf 8265105220901695832128) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778267) (lf 6789140491931134230550) (lf 778267) (lf 778267)) (lf 3522881)) (node (node (lf 14161207443) (lf 1144052852273938448) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 666610818430959630) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 7969822198936891752496) (lf 7852564549) (lf 7852564549)) (lf 94568939094032)) (node (node (lf 1351843) (lf 9298023798844391161900) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 6051207670890045292552) (lf 44535120453701) (lf 44535120453701)) (lf 13798732086116386390102) (lf 963877534318641198)) (node (node (lf 26941189349391) (lf 864790089333997620) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750395921) (lf 7305703363693911605260) (lf 53331750395921) (lf 53331750395921)) (lf 3547567) (lf 138551552344136))) (node (node (node (lf 11208417415) (lf 1135002771930857488) (lf 11208417415) (lf 11208417415)) (node (lf 100617327796375) (lf 1135030259721961544) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402717) (lf 7969822184643240591382) (lf 8389402717) (lf 8389402717)) (lf 3539277)) (node (node (lf 118208171532435) (lf 819742001116659742) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309039) (lf 1130511269750145062) (lf 4228309039) (lf 4228309039)) (node (lf 1941613) (lf 9076734929752535203888) (lf 1941613) (lf 1941613)) (lf 10939662352)) (node (node (lf 12282355879) (lf 9371954890327439704108) (lf 12282355879) (lf 12282355879)) (node (lf 1663115) (lf 7231916385199915925512) (lf 1663115) (lf 1663115)) (lf 2023641) (lf 98966986162228)) (node (node (lf 8781505959783715651750) (lf 9298167918430513791028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327135043605) (lf 6789077437138304417806) (lf 64327135043605) (lf 64327135043605)) (lf 3408159) (lf 123151745450051))) (node (node (node (lf 11610988677) (lf 100063074762768) (lf 11610988677) (lf 11610988677)) (node (lf 12416639157) (lf 1144026463994773580) (lf 12416639157) (lf 12416639157)) (node (lf 8523603999) (lf 9076734915458884042774) (lf 8523603999) (lf 8523603999)) (lf 3375457)) (node (node (lf 5972860937) (lf 9298077834343338311710) (lf 5972860937) (lf 5972860937)) (node (lf 1581121) (lf 972885277557686299) (lf 1581121) (lf 1581121)) (node (lf 69826438291503) (lf 7674737355146901635140) (lf 69826438291503) (lf 69826438291503)) (lf 107212987498526)) (node (node (lf 828759099600830600) (lf 864786790799114286) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130306960629957) (lf 7674728314962298044424) (lf 130306960629957) (lf 130306960629957)) (lf 8389566557) (lf 1135014320695902262)) (node (node (lf 11216124835161333678096) (lf 7896125297933001785398) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122610110881991) (lf 9076734911060837531662) (lf 122610110881991) (lf 122610110881991)) (lf 3457325) (lf 117660831318102))))) (node (node (node (node (node (lf 1106053) (lf 123152819290147) (lf 1106053) (lf 1106053)) (node (lf 105564995961004) (lf 1135007169977679926) (lf 105564995961004) (lf 105564995961004)) (node (lf 122609976533143) (lf 7674521155976508391444) (lf 122609976533143) (lf 122609976533143)) (lf 3506479)) (node (node (lf 25840603766799) (lf 105558753935376) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953526453) (lf 123152819290196) (lf 12953526453) (lf 12953526453)) (node (lf 17114587351) (lf 7674593222366639472676) (lf 17114587351) (lf 17114587351)) (lf 3195235)) (node (node (lf 1261056277933637652) (lf 1144001175227105310) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953559217) (lf 1130538759688732742) (lf 12953559217) (lf 12953559217)) (node (lf 17114718383) (lf 9076689904751377694788) (lf 17114718383) (lf 17114718383)) (lf 963857187447791646)) (node (node (lf 15772000427) (lf 864786793483468846) (lf 15772000427) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 9076680864566774104072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1139548161054572732) (lf 918839882200670272))) (node (node (node (lf 872488965) (lf 1144052854756982908) (lf 872488965) (lf 872488965)) (node (lf 64325255864357) (lf 918839882737614912) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288981) (lf 7674728321559367811092) (lf 6510288981) (lf 6510288981)) (lf 3359035)) (node (node (lf 44531361882121) (lf 138546787287056) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056383) (lf 1130485978969063432) (lf 2056383) (lf 2056383)) (node (lf 942183) (lf 9076734923155465437220) (lf 942183) (lf 942183)) (lf 3219847)) (node (node (lf 10671546511) (lf 810742498443296812) (lf 10671546511) (lf 10671546511)) (node (lf 112163408068740) (lf 7969633025762309292040) (lf 112163408068740) (lf 112163408068740)) (node (lf 2007157) (lf 8781623065464292442182) (lf 2007157) (lf 2007157)) (lf 1008913530458210348)) (node (node (lf 130304007577765) (lf 8265105211006091182126) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978771065159878) (lf 8781713103371979554824) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 8523620417) (lf 1144019866924638272))) (node (node (node (lf 4764852231) (lf 1008900880973791248) (lf 4764852231) (lf 4764852231)) (node (lf 1499191) (lf 9298167925027583557696) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 7969741119849947774998) (lf 1827037) (lf 1827037)) (lf 3260743)) (node (node (lf 12147925139) (lf 8264925058224903012382) (lf 12147925139) (lf 12147925139)) (node (lf 12685058221) (lf 828743699054944276) (lf 12685058221) (lf 12685058221)) (node (lf 7986798663) (lf 7969876242132420296752) (lf 7986798663) (lf 7986798663)) (lf 10939334672)) (node (node (lf 10773348923200854310916) (lf 918828889500385324) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964745) (lf 7674521149379438624776) (lf 48933166964745) (lf 48933166964745)) (lf 17114783987) (lf 107214061568046)) (node (node (lf 91276186993368266130636814) (lf 9371810779537410097204) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192721) (lf 7231952416195958210572) (lf 62128917192721) (lf 62128917192721)) (lf 3326217) (lf 963882483530252364))) (node (node (node (lf 9740205138888510980100) (lf 98961684070416) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653869361651925158) (lf 963882476215369804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 7674728322658879438870) (lf 16980386013) (lf 16980386013)) (lf 3359063)) (node (node (lf 963870386419851410) (lf 864777995511398430) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341855) (lf 1130511270421233712) (lf 8523341855) (lf 8523341855)) (node (lf 68726792233005) (lf 7969876246530466807864) (lf 68726792233005) (lf 68726792233005)) (lf 139648916504592)) (node (node (lf 11879637157) (lf 7527082325669036064814) (lf 11879637157) (lf 11879637157)) (node (lf 44535388872717) (lf 8781442887394336833544) (lf 44535388872717) (lf 44535388872717)) (lf 16443449529) (lf 864791194952532022)) (node (node (lf 1450033) (lf 864791188845625398) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400518164) (lf 7231916388498450808846) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3178789) (lf 138549404860500)))) (node (node (node (node (lf 1597573) (lf 1135030262339436640) (lf 1597573) (lf 1597573)) (node (lf 7717953587) (lf 9298167919530025418806) (lf 7717953587) (lf 7717953587)) (node (lf 9076798002144061571222) (lf 6493992585651732906004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391797)) (node (node (lf 96217938911367) (lf 1135012667535654928) (lf 96217938911367) (lf 96217938911367)) (node (lf 499763) (lf 139646433362004) (lf 499763) (lf 499763)) (node (lf 17114587295) (lf 7674638258362913259556) (lf 17114587295) (lf 17114587295)) (lf 3285391)) (node (node (lf 221203) (lf 1008893185466564638) (lf 221203) (lf 221203)) (node (lf 581699) (lf 5534653800828964536328) (lf 581699) (lf 581699)) (node (lf 7584210993) (lf 9002947964452679057476) (lf 7584210993) (lf 7584210993)) (lf 1008893184392585246)) (node (node (lf 1417261) (lf 95665028399150) (lf 1417261) (lf 1417261)) (node (lf 14966988999) (lf 8781541966586139164680) (lf 14966988999) (lf 14966988999)) (lf 115457101795695841518534718) (lf 963875879145463872))) (node (node (node (lf 4630814725) (lf 864777994168942608) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025198314593337364) (lf 9298077853035035983936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15034163414) (lf 7969885233938512265236) (lf 15034163414) (lf 15034163414)) (lf 3522875)) (node (node (lf 10035389090457605750796) (lf 1135024762163740688) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1126004373065187498) (lf 1130511267736879112) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1925283) (lf 7969786164642314584102) (lf 1925283) (lf 1925283)) (lf 3473789)) (node (node (lf 999903581552427150) (lf 9297978762848117375020) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 56630687899719) (lf 6493920521460625080328) (lf 56630687899719) (lf 56630687899719)) (node (lf 13724936101522781798452) (lf 9076770976141740277840) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 878301994572759086)) (node (node (lf 8707709976289488486564) (lf 1008901981559586862) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978771065127054) (lf 7231799293808627335180) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 7584096321) (lf 5637734467))) (node (node (node (lf 9597689991) (lf 864786790262095888) (lf 9597689991) (lf 9597689991)) (node (lf 30239992635415) (lf 9372081002112122585152) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827019) (lf 7674638250666331865110) (lf 1827019) (lf 1827019)) (lf 3424585)) (node (node (lf 5838659603) (lf 8264952079822667284510) (lf 5838659603) (lf 5838659603)) (node (lf 16980091053) (lf 936831194120192022) (lf 16980091053) (lf 16980091053)) (node (lf 7449976939) (lf 9076680886557006659632) (lf 7449976939) (lf 7449976939)) (lf 112155286855696)) (node (node (lf 12148056197) (lf 1144008871808499756) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852041) (lf 9076473698983914684424) (lf 48933703852041) (lf 48933703852041)) (lf 17114783927) (lf 98966985834548)) (node (node (lf 97318524510375) (lf 9298077846437966217268) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839167571) (lf 7305793435686459179020) (lf 5839167571) (lf 5839167571)) (lf 3457297) (lf 112163273179212))) (node (node (node (lf 11476770955) (lf 1135006070465789968) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 8265105227498765598796) (lf 1515577) (lf 1515577)) (node (lf 2072797) (lf 9002893895968383074326) (lf 2072797) (lf 2072797)) (lf 3539287)) (node (node (lf 1543675913) (lf 9371810767442782191646) (lf 1543675913) (lf 1543675913)) (node (lf 17114341567) (lf 1071953475719790619) (lf 17114341567) (lf 17114341567)) (node (lf 138554371817676) (lf 7969885253729721565240) (lf 138554371817676) (lf 138554371817676)) (lf 810737553727979550)) (node (node (lf 1368201) (lf 9371756733043346669614) (lf 1368201) (lf 1368201)) (node (lf 100344827939109294114947140) (lf 7305739390291907379208) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1040507) (lf 1008906383028650038)) (node (node (lf 35737416622097) (lf 8265006136212335362102) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426915254295) (lf 8781478919489890746382) (lf 65426915254295) (lf 65426915254295)) (lf 3162407) (lf 139646433132611)))) (node (node (node (node (lf 1597575) (lf 1144037459110920259) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 9372080996614564446262) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 7231916391796985692180) (lf 1777753) (lf 1777753)) (lf 3522869)) (node (node (lf 783713206178758790) (lf 7516782608) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 417835) (lf 9371954913417183887446) (lf 417835) (lf 417835)) (node (lf 15101321425) (lf 7674674287159932289060) (lf 15101321425) (lf 15101321425)) (lf 3195253)) (node (node (lf 1548429) (lf 1144001175227334686) (lf 1548429) (lf 1548429)) (node (lf 1630403) (lf 7231754255613330292744) (lf 1630403) (lf 1630403)) (node (lf 7986913395) (lf 9076770969544670511172) (lf 7986913395) (lf 7986913395)) (lf 107212987826206)) (node (node (lf 59926672416805) (lf 8265060175009817395246) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966988943) (lf 8707800026287440527368) (lf 14966988943) (lf 14966988943)) (lf 1148555360443547838) (lf 1008913531800387648))) (node (node (node (lf 13221601413) (lf 86868935032848) (lf 13221601413) (lf 13221601413)) (node (lf 134702591025301) (lf 105560633147456) (lf 134702591025301) (lf 134702591025301)) (node (lf 778323) (lf 9002983966861419020308) (lf 778323) (lf 778323)) (lf 3440961)) (node (node (lf 12013707411) (lf 1144037459110920208) (lf 12013707411) (lf 12013707411)) (node (lf 8389140541) (lf 1130522262853320712) (lf 8389140541) (lf 8389140541)) (node (lf 133056612024482) (lf 7231952435987167510576) (lf 133056612024482) (lf 133056612024482)) (lf 3539327)) (node (node (lf 15033958558) (lf 7896071249239915102252) (lf 15033958558) (lf 15033958558)) (node (lf 12027736550504384708614) (lf 8707529810309797806088) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 138554908754100) (lf 95662344003630)) (node (node (lf 8707709976289488437388) (lf 1144009971320356910) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418185) (lf 7674584201973245181964) (lf 62127843418185) (lf 62127843418185)) (lf 3326211) (lf 7516782659))) (node (node (node (lf 10134610055) (lf 963865983540641808) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123407855654) (lf 139646433132616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967398977738) (lf 7231952421693516349462) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3440973)) (node (node (lf 5838921751) (lf 7084369466302363254814) (lf 5838921751) (lf 5838921751)) (node (lf 4362592303) (lf 792723702625468452) (lf 4362592303) (lf 4362592303)) (node (lf 15906726059) (lf 9002902917461288992816) (lf 15906726059) (lf 15906726059)) (lf 123156241842192)) (node (node (lf 56628540203047) (lf 9371909854331165917228) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 7969732104954111623176) (lf 1663051) (lf 1663051)) (lf 1144050111280234678) (lf 963869287243235380)) (node (node (lf 105015105872015) (lf 963869283820683316) (lf 105015105872015) (lf 105015105872015)) (node (lf 1089988771729391762) (lf 9076770938758344933388) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3424537) (lf 1144026468625399884))) (node (node (node (lf 24740152582149) (lf 100061195714576) (lf 24740152582149) (lf 24740152582149)) (node (lf 4362543157) (lf 9298167931624653324364) (lf 4362543157) (lf 4362543157)) (node (lf 6510338079) (lf 9076689879462610255894) (lf 6510338079) (lf 6510338079)) (lf 3473755)) (node (node (lf 5972877321) (lf 7896125284738862252062) (lf 5972877321) (lf 5972877321)) (node (lf 12819226783) (lf 1071957873766367259) (lf 12819226783) (lf 12819226783)) (node (lf 1957999) (lf 8781587028970692018232) (lf 1957999) (lf 1957999)) (lf 864777994370547742)) (node (node (lf 1515697) (lf 819750797209681966) (lf 1515697) (lf 1515697)) (node (lf 130306155323589) (lf 8781478916191355863048) (lf 130306155323589) (lf 130306155323589)) (lf 2056435) (lf 107214598438966)) (node (node (lf 62126769446957) (lf 100063074910262) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748167) (lf 7969876223440722624526) (lf 119311441748167) (lf 119311441748167)) (lf 3326247) (lf 1008923977362178134)))) (node (node (node (node (lf 1335443) (lf 138551552344176) (lf 1335443) (lf 1335443)) (node (lf 31339638579237) (lf 1008911876090298432) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348809) (lf 7674674278363839266836) (lf 53332287348809) (lf 53332287348809)) (lf 3506487)) (node (node (lf 26939175854089) (lf 1135019264605519888) (lf 26939175854089) (lf 26939175854089)) (node (lf 1548459) (lf 1135030259722092640) (lf 1548459) (lf 1548459)) (node (lf 1013431976714764496) (lf 7969930278730879074340) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309943)) (node (node (lf 10551816850382935736334) (lf 783720900679024684) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 46734412161093) (lf 8707493781512778776584) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577880275) (lf 8781587036667273412678) (lf 16577880275) (lf 16577880275)) (lf 1144003926154002462)) (node (node (lf 90673421238059478307651620) (lf 1008901980485746734) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040681615) (lf 8707836055084459556872) (lf 16040681615) (lf 16040681615)) (lf 8523849825) (lf 1135012670153392192))) (node (node (node (lf 1105927) (lf 864785690750451728) (lf 1105927) (lf 1105927)) (node (lf 9002857885867424759972) (lf 963875880890449984) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 680011) (lf 7674584207470803320854) (lf 680011) (lf 680011)) (lf 3547567)) (node (node (lf 14161436819) (lf 8264916051025648255006) (lf 14161436819) (lf 14161436819)) (node (lf 12953559221) (lf 1130504671069667342) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 8707691961886615994416) (lf 7852564517) (lf 7852564517)) (lf 98966985670672)) (node (node (lf 1368227) (lf 9371810775139363586092) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 6493929528659879837704) (lf 48933166964805) (lf 48933166964805)) (lf 13798732086116386390070) (lf 1008901984982138926)) (node (node (lf 26941189316623) (lf 7896071253637961613364) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418129) (lf 7674638245168773726220) (lf 62127843418129) (lf 62127843418129)) (lf 3383707) (lf 139646433034307))) (node (node (node (lf 13355901063) (lf 1144009971319816208) (lf 13355901063) (lf 13355901063)) (node (lf 135801968418967) (lf 1144037459110920264) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241820749) (lf 8707691947592964833302) (lf 6241820749) (lf 6241820749)) (lf 3375445)) (node (node (lf 100615985488007) (lf 9297978755151535980574) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309023) (lf 1130512369261789222) (lf 4228309023) (lf 4228309023)) (node (lf 68727060930637) (lf 9076770958549554233392) (lf 68727060930637) (lf 68727060930637)) (lf 7516741648)) (node (node (lf 11745419399) (lf 1135001672419770412) (lf 11745419399) (lf 11745419399)) (node (lf 1679437) (lf 7305703361494888349704) (lf 1679437) (lf 1679437)) (lf 2023609) (lf 98963563241524)) (node (node (lf 8781442908838841073806) (lf 9371954894725486215220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726248130400632900) (lf 7969669057857863204878) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3440927) (lf 123158389325908))) (node (node (node (lf 13758472325) (lf 1135007169977434128) (lf 13758472325) (lf 13758472325)) (node (lf 12416639157) (lf 9372081008709192351820) (lf 12416639157) (lf 12416639157)) (node (lf 15101321431) (lf 8707836062781040951318) (lf 15101321431) (lf 15101321431)) (lf 3408225)) (node (node (lf 5973155861) (lf 9371864810638310735902) (lf 5973155861) (lf 5973155861)) (node (lf 4362543153) (lf 1130522266879852612) (lf 4362543153) (lf 4362543153)) (node (lf 13503521126143666995246) (lf 7969885260326791331908) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 918821190502998046)) (node (node (lf 1400875) (lf 7527136368864564609070) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 7969876220142187741192) (lf 130305886822541) (lf 130305886822541)) (lf 114852565098911132447113276) (lf 1144021519950659638)) (node (node (lf 11879702701) (lf 8265060179407863906358) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415303) (lf 9076770939857856561166) (lf 135804250415303) (lf 135804250415303)) (lf 3506477) (lf 1135024764781297750))))) (node (node (node (node (node (lf 1138821) (lf 123156241973344) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 963870383332311094) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 7969669061156398088212) (lf 135804116066455) (lf 135804116066455)) (lf 3522863)) (node (node (lf 96217938911371) (lf 963875879145439248) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953526453) (lf 1135030259721961556) (lf 12953526453) (lf 12953526453)) (node (lf 14967038111) (lf 6789194542823244169252) (lf 14967038111) (lf 14967038111)) (lf 3309923)) (node (node (lf 1261056277933637640) (lf 963857189192777758) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12953526449) (lf 1130533262801600592) (lf 12953526449) (lf 12953526449)) (node (lf 139654017663150) (lf 7969930296323065118788) (lf 139654017663150) (lf 139654017663150)) (lf 963877533244899358)) (node (node (lf 11745452171) (lf 9298023799943902789678) (lf 11745452171) (lf 11745452171)) (node (lf 14027415751) (lf 7674737322161552801800) (lf 14027415751) (lf 14027415751)) (lf 1139548160517701820) (lf 105564055699520))) (node (node (node (lf 2483101701) (lf 1144052852273938499) (lf 2483101701) (lf 2483101701)) (node (lf 64325255864341) (lf 7896125303430559924288) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385289) (lf 7969876226739257507860) (lf 5973385289) (lf 5973385289)) (lf 3391803)) (node (node (lf 44533509398541) (lf 139646433132560) (lf 44533509398541) (lf 44533509398541)) (node (lf 1466539) (lf 1130494775062216712) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 9076770951952484466724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375485)) (node (node (lf 12819095703) (lf 9297969755648862617644) (lf 12819095703) (lf 12819095703)) (node (lf 13222035588) (lf 8707502788712033533960) (lf 13222035588) (lf 13222035588)) (node (lf 68727329415253) (lf 9076770970644182138950) (lf 68727329415253) (lf 68727329415253)) (lf 94568939651116)) (node (node (lf 130304007577741) (lf 963865985285799982) (lf 130304007577741) (lf 130304007577741)) (node (lf 999913480043151502) (lf 6493893502061884063756) (lf 999913480043151502) (lf 999913480043151502)) (lf 8389533793) (lf 1144021520621748288))) (node (node (node (lf 2617434119) (lf 94565516541968) (lf 2617434119) (lf 2617434119)) (node (lf 31339772796967) (lf 9371954901322555981888) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810643) (lf 6789194535126662774806) (lf 1810643) (lf 1810643)) (lf 3293511)) (node (node (lf 12147925125) (lf 783713204097630238) (lf 12147925125) (lf 12147925125)) (node (lf 1548469) (lf 747680004065943574) (lf 1548469) (lf 1548469)) (node (lf 7986798631) (lf 8707746005082144538672) (lf 7986798631) (lf 7986798631)) (lf 4832387088)) (node (node (lf 10773348927598900822020) (lf 9371864818334892130348) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933703852101) (lf 7969669054559328321544) (lf 48933703852101) (lf 48933703852101)) (lf 16577880279) (lf 1135002774548742190)) (node (node (lf 91277957943850287122169894) (lf 98963563282484) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206733) (lf 7674674273965792755724) (lf 15101206733) (lf 15101206733)) (lf 3375377) (lf 1008918473160097859))) (node (node (node (lf 9195012228) (lf 963869282075574288) (lf 9195012228) (lf 9195012228)) (node (lf 9076653869361651925142) (lf 112157702914124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843421) (lf 7969876227838769135638) (lf 1843421) (lf 1843421)) (lf 3408215)) (node (node (lf 963870385950048390) (lf 7896071241543333707806) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575607) (lf 1130512369932877872) (lf 12953575607) (lf 12953575607)) (node (lf 139104127639757) (lf 8707746009480191049784) (lf 139104127639757) (lf 139104127639757)) (lf 139646432993296)) (node (node (lf 1368229) (lf 8264952088618760306734) (lf 1368229) (lf 1368229)) (node (lf 59928820162573) (lf 9002803816279254106120) (lf 59928820162573) (lf 59928820162573)) (lf 1777849) (lf 878307492667850806)) (node (node (lf 35737416622125) (lf 7527136373262611120182) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 7674638246268285353998) (lf 1761367) (lf 1761367)) (lf 3195173) (lf 138546787287107)))) (node (node (node (node (lf 1138823) (lf 1135030259721961539) (lf 1138823) (lf 1138823)) (node (lf 12282405043) (lf 9371954895824997842998) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 7674584206371291693076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424565)) (node (node (lf 10671480967) (lf 1144019866924613648) (lf 10671480967) (lf 10671480967)) (node (lf 499755) (lf 1144052852273938516) (lf 499755) (lf 499755)) (node (lf 1843297) (lf 7969786163542802956324) (lf 1843297) (lf 1843297)) (lf 3342703)) (node (node (lf 1220749) (lf 9298167906335885885470) (lf 1220749) (lf 1220749)) (node (lf 614467) (lf 6051162634893771505672) (lf 614467) (lf 614467)) (node (lf 7584194609) (lf 9076734940747651481668) (lf 7584194609) (lf 7584194609)) (lf 1008913529518686238)) (node (node (lf 59926403964965) (lf 1135002771931070510) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040730823) (lf 9002902895471056437256) (lf 16040730823) (lf 16040730823)) (lf 140204310388927) (lf 963877535526600768))) (node (node (node (lf 9463472261) (lf 918821190502694928) (lf 9463472261) (lf 9463472261)) (node (lf 134702591025331) (lf 9371864829330008408128) (lf 134702591025331) (lf 134702591025331)) (node (lf 778333) (lf 9076689878363098628116) (lf 778333) (lf 778333)) (lf 3350935)) (node (node (lf 10035389090457605750792) (lf 1144031961552699408) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1548349) (lf 1130512367248523272) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 8707655927592038826022) (lf 1990851) (lf 1990851)) (lf 3383707)) (node (node (lf 1581215) (lf 864785691287486508) (lf 1581215) (lf 1581215)) (node (lf 12027736550504451858498) (lf 6789068426640514777096) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16980549875) (lf 9076870059731589120088) (lf 16980549875) (lf 16980549875)) (lf 864786796906020910)) (node (node (lf 8707655931444491223180) (lf 9298167915131978907694) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978770662473870) (lf 7674521151578461880332) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3195139) (lf 13086916680))) (node (node (node (lf 10134560903) (lf 95662343831568) (lf 10134560903) (lf 10134560903)) (node (lf 65424633258023) (lf 112157702848584) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728715) (lf 7969786155846221561878) (lf 1728715) (lf 1728715)) (lf 3457353)) (node (node (lf 3691241495) (lf 810734801861902366) (lf 3691241495) (lf 3691241495)) (node (lf 2072765) (lf 1130517865746268182) (lf 2072765) (lf 2072765)) (node (lf 109412288176133265261412394) (lf 7674737344151785357360) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 10939432976)) (node (node (lf 810742502000967812) (lf 8265105209906579554348) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99135164195684672269221896) (lf 6493992579054663139336) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577650871) (lf 98960878886964)) (node (node (lf 97318524510351) (lf 9371864822732938641460) (lf 97318524510351) (lf 97318524510351)) (node (lf 16309215443) (lf 7969876222341210996748) (lf 16309215443) (lf 16309215443)) (lf 3522833) (lf 1135019264605519939))) (node (node (node (lf 909820592747806859) (lf 1144013269854748688) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 35737953558581) (lf 963882477960216652) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 9076680872263355498518) (lf 1826911) (lf 1826911)) (lf 3359067)) (node (node (lf 3825393685) (lf 86868935376926) (lf 3825393685) (lf 3825393685)) (node (lf 12819292335) (lf 1107982273275625499) (lf 12819292335) (lf 12819292335)) (node (lf 138554371817644) (lf 9076689898154307928120) (lf 138554371817644) (lf 138554371817644)) (lf 819744752982736926)) (node (node (lf 1450149) (lf 7084369475098456277038) (lf 1450149) (lf 1450149)) (node (lf 100344827939109294114947084) (lf 7674674271766769500168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1007723) (lf 1008913531129298998)) (node (node (lf 62126769446959) (lf 864791191529979958) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426780905495) (lf 9002839848374808018958) (lf 65426780905495) (lf 65426780905495)) (lf 3211559) (lf 139651063988308)))) (node (node (node (node (lf 1204363) (lf 1144037463741677664) (lf 1204363) (lf 1204363)) (node (lf 16308953267) (lf 918839882200711232) (lf 16308953267) (lf 16308953267)) (node (lf 53332287348821) (lf 7305703368091958116372) (lf 53332287348821) (lf 53332287348821)) (lf 3359031)) (node (node (lf 9346855575561) (lf 138546787188752) (lf 9346855575561) (lf 9346855575561)) (node (lf 94905178124558540946620442) (lf 1135024762163953750) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305049) (lf 7969822192339821985828) (lf 15101305049) (lf 15101305049)) (lf 3277173)) (node (node (lf 1810573) (lf 9372080983420424912926) (lf 1810573) (lf 1810573)) (node (lf 1663171) (lf 7305541231908302716936) (lf 1663171) (lf 1663171)) (node (lf 16577896691) (lf 9076870048736472842308) (lf 16577896691) (lf 16577896691)) (lf 1134996726899245086)) (node (node (lf 59926672416781) (lf 918829989012013102) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040730767) (lf 8781587002582412951560) (lf 16040730767) (lf 16040730767)) (lf 1148555359906676926) (lf 105564055928896))) (node (node (node (lf 11074183301) (lf 1134993975837704208) (lf 11074183301) (lf 11074183301)) (node (lf 103915996881045) (lf 1135012667535818816) (lf 103915996881045) (lf 103915996881045)) (node (lf 778315) (lf 9076897043945958047764) (lf 778315) (lf 778315)) (lf 3473729)) (node (node (lf 14161191059) (lf 138546787516432) (lf 14161191059) (lf 14161191059)) (node (lf 4094074925) (lf 1130533257969762312) (lf 4094074925) (lf 4094074925)) (node (lf 7852630117) (lf 7305739412282139934768) (lf 7852630117) (lf 7852630117)) (lf 89620801110032)) (node (node (lf 303139) (lf 8265006130714777223212) (lf 303139) (lf 303139)) (node (lf 14430036103) (lf 8781316786604770230280) (lf 14430036103) (lf 14430036103)) (lf 2023543) (lf 107214061240366)) (node (node (lf 1433647) (lf 9372080992216517935150) (lf 1433647) (lf 1433647)) (node (lf 44535388905489) (lf 9002749775282748817420) (lf 44535388905489) (lf 44535388905489)) (lf 3449251) (lf 13087146056))) (node (node (node (lf 11208351879) (lf 1008901980485435408) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855638) (lf 117655261069384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321749) (lf 7305739397988488773654) (lf 6510321749) (lf 6510321749)) (lf 3457357)) (node (node (lf 47832447049751) (lf 7527091324072197799966) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592287) (lf 1130517866685792292) (lf 4362592287) (lf 4362592287)) (node (lf 16040943787) (lf 9076689893756261417008) (lf 16040943787) (lf 16040943787)) (lf 123151745310736)) (node (node (lf 10847144907794593103878) (lf 1008900882047959084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679563) (lf 6494001586253917896712) (lf 1679563) (lf 1679563)) (lf 2023669) (lf 1008905283517022260)) (node (node (lf 131403384938639) (lf 9371909858729212428340) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 6493920524759159963662) (lf 64327403610181) (lf 64327403610181)) (lf 3490073) (lf 117653516222531))) (node (node (node (lf 42334217707533) (lf 963870381587218448) (lf 42334217707533) (lf 42334217707533)) (node (lf 1405158271937331252) (lf 9371954907919625748556) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 8523604055) (lf 7969930271034297679894) (lf 8523604055) (lf 8523604055)) (lf 3539291)) (node (node (lf 5973155863) (lf 8265060166213724373022) (lf 5973155863) (lf 5973155863)) (node (lf 17114325167) (lf 1130534360702631992) (lf 17114325167) (lf 17114325167)) (node (lf 69826572574767) (lf 8781623057767711047736) (lf 69826572574767) (lf 69826572574767)) (lf 878307491057238046)) (node (node (lf 1450121) (lf 9297978763947629002798) (lf 1450121) (lf 1450121)) (node (lf 114912724033677) (lf 9076626821371245559816) (lf 114912724033677) (lf 114912724033677)) (lf 2056427) (lf 1135007172595253302)) (node (node (lf 62125695672337) (lf 1135007169977581622) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415315) (lf 7674737325460087685134) (lf 135804250415315) (lf 135804250415315)) (lf 3375405) (lf 117658683834454)))) (node (node (node (node (lf 1597587) (lf 139648916504688) (lf 1597587) (lf 1597587)) (node (lf 64325255864371) (lf 105560633049152) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288983) (lf 7969822183543728963604) (lf 6510288983) (lf 6510288983)) (lf 3522871)) (node (node (lf 44531361898505) (lf 1144026463994478608) (lf 44531361898505) (lf 44531361898505)) (node (lf 2056381) (lf 1144037459111051360) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 8707800041680603316260) (lf 843877) (lf 843877)) (lf 3342711)) (node (node (lf 10551960965571011592206) (lf 9371729710346070769708) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115941660810297348) (lf 9076428662987640897544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577880243) (lf 9002947965552190685254) (lf 16577880243) (lf 16577880243)) (lf 1144001175226966046)) (node (node (lf 90673421238059478307651596) (lf 95665028497454) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966907023) (lf 8781623031379431981064) (lf 14966907023) (lf 14966907023)) (lf 8523849793) (lf 1135012667535679552))) (node (node (node (lf 2617319431) (lf 918828887084204048) (lf 2617319431) (lf 2617319431)) (node (lf 9002857885867424759956) (lf 9298122889031309770816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 679963) (lf 7969732112650693017622) (lf 679963) (lf 679963)) (lf 3293509)) (node (node (lf 945853788350218387) (lf 774706004842872862) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953559213) (lf 675621316220600340) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 8781478938181588418608) (lf 6778560549) (lf 6778560549)) (lf 107214597963792)) (node (node (lf 1400995) (lf 94565516771372) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 6789077433839769534472) (lf 40136939708425) (lf 40136939708425)) (lf 13798732086116386258998) (lf 1008913530592428078)) (node (node (lf 61026184060967) (lf 8265006135112823734324) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192777) (lf 7969786150348663422988) (lf 62128917192777) (lf 62128917192777)) (lf 3178761) (lf 139651063988296))) (node (node (node (lf 13356032135) (lf 819754091852234768) (lf 13356032135) (lf 13356032135)) (node (lf 105015642742935) (lf 138546787516488) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369941) (lf 9002839852772854530070) (lf 8389369941) (lf 8389369941)) (lf 3391829)) (node (node (lf 118209782210711) (lf 9371765731446508404766) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341879) (lf 828759092217905179) (lf 8523341879) (lf 8523341879)) (node (lf 68727060930605) (lf 9003074054247129382960) (lf 68727060930605) (lf 68727060930605)) (lf 13087146000)) (node (node (lf 12282290311) (lf 1144008871808729132) (lf 12282290311) (lf 12282290311)) (node (lf 44535388921925) (lf 7674638242969750470664) (lf 44535388921925) (lf 44535388921925)) (lf 16577667257) (lf 107214464221236)) (node (node (lf 8781505959783715651726) (lf 1135006070466281524) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762089264516544363790356) (lf 9076473702282449567758) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3473695) (lf 10939662420))) (node (node (node (lf 13758734477) (lf 1144014369366392848) (lf 13758734477) (lf 13758734477)) (node (lf 12953526455) (lf 117655261069396) (lf 12953526455) (lf 12953526455)) (node (lf 1843423) (lf 8781623039076013375510) (lf 1843423) (lf 1843423)) (lf 3473761)) (node (node (lf 5973155849) (lf 1008893184392724510) (lf 5973155849) (lf 5973155849)) (node (lf 11806208975238779568176) (lf 1130538759554515012) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17114718443) (lf 8707755023276515573828) (lf 17114718443) (lf 17114718443)) (lf 89620801552414)) (node (node (lf 3154485291) (lf 864786791604420654) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 8707745983091911983112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104664527069) (lf 105564055601216)) (node (node (lf 106114751783085) (lf 918834387058524214) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441649815) (lf 6493929535256949604372) (lf 119311441649815) (lf 119311441649815)) (lf 3359023) (lf 1135024762163740739))))) (node (node (node (node (node (lf 1204357) (lf 123152819290179) (lf 1204357) (lf 1204357)) (node (lf 3691421747) (lf 9298122883533751631926) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 8707538824106122330132) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309873)) (node (node (lf 10671480971) (lf 1008911876090232848) (lf 10671480971) (lf 10671480971)) (node (lf 1515701) (lf 1144037459110920276) (lf 1515701) (lf 1515701)) (node (lf 2089183) (lf 7231916400593078714404) (lf 2089183) (lf 2089183)) (lf 3342691)) (node (node (lf 1261056277933621256) (lf 9298122870339612098590) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 869299194305118384) (lf 1130538760896692312) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7584211053) (lf 8707800059272789360708) (lf 7584211053) (lf 7584211053)) (lf 1008893184392323102)) (node (node (lf 15772016811) (lf 9371810776238875213870) (lf 15772016811) (lf 15772016811)) (node (lf 16040730827) (lf 7969885227341442498568) (lf 16040730827) (lf 16040730827)) (lf 2089087) (lf 105558753960000))) (node (node (node (lf 4630585349) (lf 1144052856904466556) (lf 4630585349) (lf 4630585349)) (node (lf 64324987297813) (lf 8265060184905422045248) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288969) (lf 9076680871163843870740) (lf 6510288969) (lf 6510288969)) (lf 3473723)) (node (node (lf 44533509398537) (lf 1008923970718318608) (lf 44533509398537) (lf 44533509398537)) (node (lf 2056371) (lf 1130500272620437512) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 6789194543922755797030) (lf 1990891) (lf 1990891)) (lf 3391869)) (node (node (lf 14966579351) (lf 8264961094718503436332) (lf 14966579351) (lf 14966579351)) (node (lf 112163408068740) (lf 9076437670186895654920) (lf 112163408068740) (lf 112163408068740)) (node (lf 68727329169461) (lf 9076870049835984470086) (lf 68727329169461) (lf 68727329169461)) (lf 107213927350316)) (node (node (lf 130303739076749) (lf 9298122879135705120814) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071971074081079438) (lf 7674485122781442850828) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 8389533761) (lf 112161125400648))) (node (node (node (lf 4764917767) (lf 1135001672419213328) (lf 4764917767) (lf 4764917767)) (node (lf 31339772698647) (lf 1135012667536048192) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 7231916392896497319958) (lf 1810635) (lf 1810635)) (lf 3342663)) (node (node (lf 98966046916740) (lf 9297942726354516951070) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980091061) (lf 828744798566572054) (lf 16980091061) (lf 16980091061)) (node (lf 6912794663) (lf 8781532981377116962864) (lf 6912794663) (lf 6912794663)) (lf 13086818320)) (node (node (lf 12148121765) (lf 1008900880974118956) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 8707538817509052563464) (lf 44535120437257) (lf 44535120437257)) (lf 16577880247) (lf 1135002771931029550)) (node (node (lf 91277957943850287122169870) (lf 1144013269854912564) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15034097868) (lf 7969822179145682452492) (lf 15034097868) (lf 15034097868)) (lf 3408145) (lf 1008918479804039244))) (node (node (node (lf 1006739467) (lf 1008905279020367888) (lf 1006739467) (lf 1006739467)) (node (lf 9076626847213796245654) (lf 1135019264605585484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353229) (lf 8707745990788493377558) (lf 16980353229) (lf 16980353229)) (lf 3424599)) (node (node (lf 963870386419851398) (lf 864777997390446622) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575599) (lf 1062946276330831899) (lf 12953575599) (lf 12953575599)) (node (lf 139104127639725) (lf 9076680890955053170744) (lf 139104127639725) (lf 139104127639725)) (lf 783713201077731358)) (node (node (lf 1450151) (lf 810743597954924590) (lf 1450151) (lf 1450151)) (node (lf 51132458639373) (lf 9076590792574226530312) (lf 51132458639373) (lf 51132458639373)) (lf 135256306548920) (lf 100066497462326)) (node (node (lf 26941189365777) (lf 864791189650931766) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426915254343) (lf 7969786151448175050766) (lf 65426915254343) (lf 65426915254343)) (lf 3260709) (lf 138551552344148)))) (node (node (node (node (lf 1204359) (lf 1135030264486920288) (lf 1204359) (lf 1204359)) (node (lf 12148170899) (lf 1135007169977909302) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 9002758786880050085908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473717)) (node (node (lf 11745222791) (lf 112155286896656) (lf 11745222791) (lf 11745222791)) (node (lf 516147) (lf 1008923971792142422) (lf 516147) (lf 516147)) (node (lf 12986944728738600517712) (lf 8707655926492527198244) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457393)) (node (node (lf 1548437) (lf 9371954882630858309662) (lf 1548437) (lf 1548437)) (node (lf 680003) (lf 6493884492663606050824) (lf 680003) (lf 680003)) (node (lf 7583965233) (lf 8707836088069808390212) (lf 7583965233) (lf 7583965233)) (lf 89620801781790)) (node (node (lf 59926403964941) (lf 1144009971320029230) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027382927) (lf 9076689871766028861448) (lf 14027382927) (lf 14027382927)) (lf 1148555360443678942) (lf 1008911880586788928))) (node (node (node (lf 10000343173) (lf 963857187447488528) (lf 10000343173) (lf 10000343173)) (node (lf 134702322573477) (lf 963875879145603136) (lf 134702322573477) (lf 134702322573477)) (node (lf 761939) (lf 7969930269934786052116) (lf 761939) (lf 761939)) (lf 3375425)) (node (node (lf 10035389090457605734408) (lf 123152819290128) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362575925) (lf 1130517864806744072) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 7969876236634862157862) (lf 1990819) (lf 1990819)) (lf 3408255)) (node (node (lf 1843359) (lf 7527136367765052981292) (lf 1843359) (lf 1843359)) (node (lf 12027736542807803314182) (lf 7674512142180183867400) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16443662517) (lf 864786790463569966)) (node (node (lf 8707709976289488486540) (lf 9371954891426951331886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 7969669056758351577100) (lf 1712209) (lf 1712209)) (lf 3219847) (lf 117653516124227))) (node (node (node (lf 11208302727) (lf 918829986595848208) (lf 11208302727) (lf 11208302727)) (node (lf 65424633159703) (lf 1144026463994478664) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 8707655918795945803798) (lf 2056403) (lf 2056403)) (lf 3539273)) (node (node (lf 5838725143) (lf 9297969747952281223198) (lf 5838725143) (lf 5838725143)) (node (lf 1564735) (lf 972859991139221526) (lf 1564735) (lf 1564735)) (node (lf 16040960235) (lf 7969885249331675054128) (lf 16040960235) (lf 16040960235)) (lf 117653516083216)) (node (node (lf 1368103) (lf 963864885774172204) (lf 1368103) (lf 1368103)) (node (lf 12101460469257547055112) (lf 6789140484234552836104) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 140204310421687) (lf 918833290969448500)) (node (node (lf 131403519221931) (lf 98963563380788) (lf 131403519221931) (lf 131403519221931)) (node (lf 14430134419) (lf 9076680866765797359628) (lf 14430134419) (lf 14430134419)) (lf 3375385) (lf 1135019269370642508))) (node (node (node (lf 1155085) (lf 864791188308672528) (lf 1155085) (lf 1155085)) (node (lf 3825655861) (lf 9371909871923351961676) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 7674737329858134196246) (lf 6510338135) (lf 6510338135)) (lf 3391835)) (node (node (lf 5972877333) (lf 1134993975838048286) (lf 5972877333) (lf 5972877333)) (node (lf 12819292319) (lf 1130511270958104632) (lf 12819292319) (lf 12819292319)) (node (lf 130307833036972) (lf 7969930289725995352120) (lf 130307833036972) (lf 130307833036972)) (lf 819741998096760862)) (node (node (lf 1515685) (lf 7896026214343152943150) (lf 1515685) (lf 1515685)) (node (lf 130306155323595) (lf 7969822176946659196936) (lf 130306155323595) (lf 130306155323595)) (lf 2072827) (lf 100066497790006)) (node (node (lf 62125695688721) (lf 9298023804341949300790) (lf 62125695688721) (lf 62125695688721)) (node (lf 103366625961301253300994070) (lf 9076626824669780443150) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3260711) (lf 1008923975214694486)))) (node (node (node (node (lf 1335435) (lf 138549404860528) (lf 1335435) (lf 1335435)) (node (lf 8929043885775664726162) (lf 105558754000960) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106603593) (lf 7969786154746709934100) (lf 48934106603593) (lf 48934106603593)) (lf 3408183)) (node (node (lf 26939175854093) (lf 139646433034256) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564861) (lf 1144031961552912470) (lf 1564861) (lf 1564861)) (node (lf 15101305041) (lf 7674728330355460833316) (lf 15101305041) (lf 15101305041)) (lf 3211639)) (node (node (lf 120958896734348) (lf 7084333445201925619756) (lf 120958896734348) (lf 120958896734348)) (node (lf 1728707) (lf 7674476113383164837896) (lf 1728707) (lf 1728707)) (node (lf 16443662547) (lf 7969930297422576746566) (lf 16443662547) (lf 16443662547)) (lf 1134993975838007326)) (node (node (lf 59926403915789) (lf 9298077843139431333934) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681671) (lf 9002947931467330224136) (lf 16040681671) (lf 16040681671)) (lf 9408965512754617893054) (lf 105560633008192))) (node (node (node (lf 13221666949) (lf 1144001175226662928) (lf 13221666949) (lf 13221666949)) (node (lf 134702322458773) (lf 1144019866924777536) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007711) (lf 6493992586751244533782) (lf 1007711) (lf 1007711)) (lf 3506497)) (node (node (lf 12013723795) (lf 139646433361936) (lf 12013723795) (lf 12013723795)) (node (lf 8389107765) (lf 1130538755527983112) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 7674674293757002055728) (lf 7315693605) (lf 7315693605)) (lf 86865915133968)) (node (node (lf 319523) (lf 864785693971841068) (lf 319523) (lf 319523)) (node (lf 117661100425350) (lf 9076464691784659927048) (lf 117661100425350) (lf 117661100425350)) (lf 69826975031351) (lf 95668451049518)) (node (node (lf 26941189349415) (lf 819754095744565300) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192781) (lf 6789194529629104635916) (lf 62128917192781) (lf 62128917192781)) (lf 3482023) (lf 138546787188803))) (node (node (node (lf 13355835527) (lf 95665028186128) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669479) (lf 1144031961552699464) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 7674674279463350894614) (lf 6510321741) (lf 6510321741)) (lf 3490125)) (node (node (lf 100615985488019) (lf 8264961087021922041886) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523358271) (lf 1130504672680280102) (lf 8523358271) (lf 8523358271)) (node (lf 9224444023324234301610) (lf 7969930285327948841008) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 123158389325840)) (node (node (lf 10847144912192639614982) (lf 9298167914032467279916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1925323) (lf 6789194527430081380360) (lf 1925323) (lf 1925323)) (lf 16577896633) (lf 1008913530995081268)) (node (node (lf 7010555477762724118670) (lf 1008905280094470196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327403610133) (lf 6124994650483552600078) (lf 64327403610133) (lf 64327403610133)) (lf 3359007) (lf 117660831105108))) (node (node (node (lf 11610988683) (lf 1008906378532012048) (lf 11610988683) (lf 11610988683)) (node (lf 106115288719541) (lf 1135019264605814860) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376054815) (lf 8707800033984021921814) (lf 6376054815) (lf 6376054815)) (lf 3318163)) (node (node (lf 3825377289) (lf 918821192918990878) (lf 3825377289) (lf 3825377289)) (node (lf 17114325151) (lf 1130512371275055172) (lf 17114325151) (lf 17114325151)) (node (lf 69826438324271) (lf 9002983986652628320312) (lf 69826438324271) (lf 69826438324271)) (lf 86866250981406)) (node (node (lf 1515657) (lf 9371765740242601426990) (lf 1515657) (lf 1515657)) (node (lf 130306155323533) (lf 7305793433487435923464) (lf 130306155323533) (lf 130306155323533)) (lf 8389566573) (lf 1135007169977540662)) (node (node (lf 62126769446929) (lf 1144014369366540342) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311441748119) (lf 7969930266636251168782) (lf 119311441748119) (lf 119311441748119)) (lf 3391789) (lf 117655261069379)))) (node (node (node (node (lf 7158066364012550996100) (lf 139646433361987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64324987412517) (lf 1135012667535720512) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401673) (lf 8707691946493453205524) (lf 5973401673) (lf 5973401673)) (lf 3178809)) (node (node (lf 44533509398543) (lf 123151745450000) (lf 44533509398543) (lf 44533509398543)) (node (lf 1564851) (lf 9372081019704308629600) (lf 1564851) (lf 1564851)) (node (lf 942181) (lf 8781587017975575740452) (lf 942181) (lf 942181)) (lf 3449251)) (node (node (lf 10551960982613777399830) (lf 7527082324569524437036) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13691822274) (lf 6493893499862860808200) (lf 13691822274) (lf 13691822274)) (node (lf 16309182643) (lf 9076734941847163109446) (lf 16309182643) (lf 16309182643)) (lf 864785697394393132)) (node (node (lf 130304007577771) (lf 1135002771931168814) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040648847) (lf 9002983960264349253640) (lf 16040648847) (lf 16040648847)) (lf 8523751521) (lf 1135014321366990912))) (node (node (node (lf 4764803079) (lf 94563637493776) (lf 4764803079) (lf 4764803079)) (node (lf 9002839869819446395028) (lf 9371909865326282195008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 614427) (lf 7231871356900223533078) (lf 614427) (lf 614427)) (lf 3162439)) (node (node (lf 1220629) (lf 9297933719155262193694) (lf 1220629) (lf 1220629)) (node (lf 1581245) (lf 792714901499109396) (lf 1581245) (lf 1581245)) (node (lf 7986864231) (lf 7305793455477668479024) (lf 7986864231) (lf 7986864231)) (lf 105564055535632)) (node (node (lf 1466531) (lf 1144008871808401452) (lf 1466531) (lf 1466531)) (node (lf 48933703852103) (lf 7231799291609604079624) (lf 48933703852103) (lf 48933703852103)) (lf 13798700558169410289718) (lf 95668451278894)) (node (node (lf 25841409253391) (lf 864790092018352180) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750363153) (lf 8707655913298387664908) (lf 53331750363153) (lf 53331750363153)) (lf 3211529) (lf 112155823800387))) (node (node (node (lf 1122313) (lf 864790088797028368) (lf 1122313) (lf 1122313)) (node (lf 135801968320663) (lf 139646433361992) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369933) (lf 9076626829067826954262) (lf 8389369933) (lf 8389369933)) (lf 3424597)) (node (node (lf 819742003734659206) (lf 864777994706092062) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228243487) (lf 828759096714264624) (lf 4228243487) (lf 4228243487)) (node (lf 62129722466349) (lf 7305793459875714990136) (lf 62129722466349) (lf 62129722466349)) (lf 138549404860432)) (node (node (lf 100617059360903) (lf 9372080991117006307372) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336231399437) (lf 7969786148149640167432) (lf 42336231399437) (lf 42336231399437)) (lf 2007257) (lf 1135006073083625524)) (node (node (lf 8781505959783715618958) (lf 1144013269855240244) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632852) (lf 7674584203072756809742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3490079) (lf 7516880963))) (node (node (node (lf 918828891447050372) (lf 105557948629008) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953526455) (lf 1135024762163740756) (lf 12953526455) (lf 12953526455)) (node (lf 17114603743) (lf 9002983967960930648086) (lf 17114603743) (lf 17114603743)) (lf 3514795)) (node (node (lf 1261038683465875464) (lf 86868935475230) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953575609) (lf 972886377069330459) (lf 12953575609) (lf 12953575609)) (node (lf 140203773485231) (lf 8781541999571487998020) (lf 140203773485231) (lf 140203773485231)) (lf 86867056287774)) (node (node (lf 11745468587) (lf 7896071250339426730030) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 8781532959386884407304) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104664527037) (lf 105557948653632)) (node (node (lf 12953460911) (lf 9298077847537477845046) (lf 12953460911) (lf 12953460911)) (node (lf 135804116164807) (lf 6789077440436839301140) (lf 135804116164807) (lf 135804116164807)) (lf 3408175) (lf 1135024766928781398))))))
set_option maxRecDepth 524288 in
private def p21619 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2c19883e70986190432286a30cee1a0c2f8869b0a72161c2c48c9f02ce320c09b8155094a06d42648504807b00f40b38c828b7b15042de45bf826e16fa2a0c54119461a742e18c828d3b059c19746938492091c6fa8ca28b8700f412485c30c0d16f66f78c98865f322c04d8bdf15aa16f42ad81691946320c01e832f0d2516f602f85bd02f11a4e64c839f073a327c2c7850b0b12297a2a0c5590a81170e2f9862d0c8e170a31fc3131ba1170e01f8db884d30c2c12782690c0e17066ed8644865f04dc261832f0c8a19dc2f8860702aa090c12781b51ae230ea2decc8b01422ecc25a8df0865f130c197437b86f60c8a25ac0f71bc912866f085f287f70c4c1fd41259b6a324a010c1250942127c24e84b5193a36f46518d75190600f42de8c930aca18fc18980210b86170431686770d3a17c419b815507ca06d429c85870b121a4a2dec03d0492055c031c5eb0d4216f46f380629aeb37c425a8c9d1bd232642a0831315aa157c19b8ca109020fcc25c8c97063e35d41b884529bbf150c25944b5896a32842af85611bbd37ce01f83309bdb14641554de9893a37b26dec5590ab6377a6d1c62d0d3915fe27584ef0afe368a12bc6770d3507e60798c9a824b2b540fc82571bd2326c6f78c930ab6328c0b48c83026e00f426280210b8219dc2f8815702aa03cc07c8243036a30ec6068d67024a049c091859317be0704349cdc9193d16fe2628dbc87af133c27742579932095c6f18c8284af37c42a08c991bce156412b4325862236b20fccc9d03f20c4c6f48c9b1be6320c01e8def192600842df86a30d26156c2b08ca31942144c2bb852907aa0f5c013cc971b5a3032010c31300c600840138325192d37d62028c3a9be737bc6f8c169192537be6f4854181fa326a29ec1870555128e2a084a30a7937a66f48565192537a6189833707fa36d20fccc9d03f232626dac0f11875181e09b84c702ad07e66f381f904af328c2618db483f3378c641803f1bce018c2e086770c0e37a461d81f904ae03c46494ded9bce36d26f5c6a90cf6123a0fcc13b02c2059c0b481b5191607e46494de9827605a412f8c9302c2059c0da8c8b03f3143417d81f89bc700fc6f38de300c5379e01080271aee325a6eac1bb02a918fe64c8c9b007e328c198863f0d4216f403180f91baa37960868c0c9bc7170c6f0c62d0c8e36e26efcc9b01fa324a198c30b09860f9c1984ddd8006004c1924ddb8cee17c26ecc4a70a09375e0de8154881f0c4c6d8440d881a11242074dd5804a008c5d9426989860fb4198426784ce0a7c1344dd3805a36fa6e8c3fd066d373e003800301bd090600180e0847f090414c823e8d2f129429c86830d461a5a6afc2f51abd039e15982af05622492071c0e7001e038a6c1c54b1b0537361aa83a48b2b0a7414b85948d571aac2fcc6910bf1372e0be81c69b93133c2824dc785da09826e2c0b101c1050e09a8029032e050a6e1c0b1018d370603480929b7f01a403f4dab852a36ac352462b852a18ec31546198d3e1862193c311064d060609e8181003d36d601f8db49b7b09240ab4dbb802212ca6dcc4c7065f0c2c19746958d161a526dbc13b09650fde05c83f707a536d6185832f00c618fc35085bc8cbf1a7c32f4db381260e926d8c031064936be25985730a36114a6d6c037064936ae3568622865b0c2c1964da98d4218fa6d3c1350285369602680649b4315cc6d04da3833e0aaa6d0c51708a5367e24582f70b2936761dc80aa8aa315c424185510b25366e08482db019a047a6ccc2eb0ae2150c2c945858ae20bac23f85930582118c2c284cf0a29365e23f8d958ae20bac2ca4d9388ee0424067811d1b230fc46c7c5b50bb5363648785991215362e6c58a45148216645214d8b9b162a742ce8a9a9b1716842d38a9e9b13119c2c245af86ae15d424384fd0b2a0a8426b45158ade160c28a84b2864300dc19045ad800216bc2d64d878ae2150c2c984490a41174e34f85d29b0b0bd42cb4d8385e216421fdc3fb066d07360918d7b01ce038417681cd016e02e41558399073a0c0c2298d8188ca04ca6bfc215055535f610682629af7048c6bd80928c4317943104d7b802a03826bcc0b101c9165e2b885969aef0c441924d7586f20c7a1c5c385071610042294d7380720c8a6b8c12301be005404945e58d46179211bc035046e031a6b7c46106aa0f141bf4d6b8b3e166c4ad4d63871e35aa2ebcd630bad35b62b885949ad70e340ee4d69827605826b3c0b101bd359604881dc9ac71ab433c4d61812205fc0ee4d5f8ae2121c28185949abb04bc47b461389b2066a2dcc5b90c2519a62b785848cc71ab433145f78d5217da333c67f0cd116d62da86669ab719a433f861a8c7b18f433b85e88b2315c42c8484d83ee07b44264d59899e13b2347c17f03b116de2db868e9aaf0a2c12a4d55854a07826a9c13d027e0aaa6a8c17f035d16ee2dd861504a934f61688d3c9a9f16dc2e580aa9a9b051c16181a89a9708ac318860b8d52182a6a4c315062e114a6a3c3cb07e1351626e819c9a8705fc16182aa9a830f242294d3f8586051c0d84d3d840e095269dc5e31a731a842f546398b7218e2302c5b90c09180634886008bfb1ab42fe46a78d521a9a69bc62f1a6b1ab42eb45df8cfe177a699c2c3035534c6084847305aa047a697c3570745) (ReplayFast.packedGroup 6 0x13aa6b8c4a709d535160ac81d69a7b01d404181e702423674651c5cb0bb9328625e8028826f131c09b4c9f8166085a1e8c05507a132760e386010c49326e23f8592993318241154c9780c617d40ce4c939ab60fc228cc519042d322e2438592990700cc1934c3b87961102606c18905552f7e1788592807300e46bb43f987f20fcc229432380660c8a336c36d0caa19b21cec39907390fee26083fa9767088c25d8144832308341324157809e009a014c0290322369a022c045048e055a5a8c65f0cdd2b56221840a8c7b012c013425f897a369c31e825e8d5b120420346a98c2e09520dec4c7009206f42f543d183aa35a205ec55307a2147405e46a38a5a12ca0d0c1a100d7134c03546a185ca0c1a34fc18709651a76224844d07511a66244812a80d701ac0c4469388c2126a348c35506f91a3623185808d17360424d81328a37146c1e9468989120bbc095403180620c9a343c35506fd1a1602883368d07122c095467f88fe126a32ec65d0b82181a2f5c5eb0cb9191e07d8c0a8bd7191c2f58136888f110c223467788fa3732223c447074912e66a484b88ceb014c6b8465780a635ea31dc2b91a890c8e188832286f701241bd45858b0a365a08dc1090235048608481208af715a42bd4145826a05120aac26d1a79047e084811e823b042408e4137826e05522c5c56b0b150cce18583328c3b18ec30e45e18c7617822e6c63b0b9918b633f86568bab19fc2ea45b38c5a16ca000c6770001191633b86448cab1a4432a464d8d2219322e5c6910b95192e34f864a8c1b1a7c30646278d52189a2d8c6a90b61194635486508c531ab431446158d5a1852339c68b0d31133634484cc894b1a1c25246718d0a1292220c675088119be33884408cdb19cc22046298cda1102313c66f08810a5631482948c4b189c14a45b18c4a0a52000c5b1000116ce2d980008c0f01243034143896e050a1fbc31707ed19760248db88b2b11fc2ca46438ade3622190c311064114862b98520831304f40c4458f8ae2163a2c9c5710b25053609c814c89af15d426b45838ade160a2c0c56f0b010cde1898336842f04fc10b43d3862e0f4a18fc311063d049624381248aa30bc42a8463f8ae2367a1bac3111ae50c8e1ba83228c470a94150826283670c446d841ad835a0a6c0d9461f8b46277a2f9c4cf09d517ae31685f28b870bcc09945bd805e36922a0c04b00c914fe1aa83a289f71aa432e44b99b42114c05c83d2863b04dc0e0815484bf0c2418e4157826e055a0b0c0590276097c0b0449f8112007a1fdc1371bad0eae6f5865c839b068415541258a063612010c12509f604942b28c9b0042073418983490756325a1f3c05b0c7d0eae6d680f918190e761ce845283f30c4c02d8405066d04960fc8125181a00bc0e681f9065f01440324125824a326c07d8c92824b324c0928c83039a0c4c0fc8051066e1a4c1f283fb0c7e328c61d84c5008a157c25c8ca083f3324c0e68b5103f22d446498def039907e602d8db4824b324c09281cd00ba37ba0e6cc990616073401d832f16a201340278c3b1906131c0fc8c930aca156c2b08c9b194632841f4824f075507e61978b5107ce07e464d43e7839a0cbc5a8804f1906013461d82471932131c01d830b0ab2157c6518ca107da0eae289853f07ce1a62197cc9900420d0c19e8c9b192e1594192832e83f3073402680f51875073664c8021039a15942a041cd993207340108c9b06862d4419d81f9192d08961aa8452839b324c64c81cd16a208940ba8c8a874f0e9c22583aa844b157c6508559194608940b58c82844b0bec02482490b7e17ac350861f04ea089424f454199360d0c27dc17716a10f9e3458643066507366498021067a325c19281cc866313ec2f9862d0d190cbe0e68c9284d3048c07041f9806201920e6c0f7181904960b58b5080c71ab4311829480430084031805b00a230ec5a881250aca07e2092c05116a2016c0924063804200ec64c826900c601340278c3b1906131c2b2855b0ac2326c6518ca107d20cc4289824f0399018e010826919322d441978c83098e15942ad85611936328c6508df307ce144c32286770d3614fc1278c3b00c605cc645406380a62f7c01d809b00c614e609b8dd48993360409984b588fa126a197cb5100b230ec0fc856504d3326401d8c93096a01340278c3b065e320c61d855904d2328a25acc9916a2324c092805900a6320c5ef8de3012a12d45d94403825e038a1bdc2470c0d00860108b5106f605dc6498313066e05ac6418693099218fc64d849d0806324a264c16b1906324c1f28c3b008a03d464d85590abe328c65084c5097316fc289853f1b4617ca250c54d04cd0dee0108b5102ee3264649837b193603ec24fcc0d093b00bc032440381f630321bdc559194605ac6418049094216fa197c0f5193500fe2a6840c807b0a6c0eb4027805a0192010c021007a00fc1898def192615942b08c9b194203e425c8026807f00f424f849d193200fc1978c930aca156c64d8ca301f203cc19883e7181a30ec32280b10cee1a6c29f82431ace03942428123074a1134203432f8a82326212bc31100660dea0e6c64504ae14fa01ecad5065e00f42de8c930aca156c2b08c9b1946328428984c9193203e40798c0d18760c140868bb3012a2f7c09181cd02663604201849a8993)) (q (ReplayFast.packedGroup 6 0x814031449f85be0482045c08f093d0216045808480f7031403d4e3d828208e26e0c08305be38f26dfcdc1000636fa730ce61096605f439e4e6d8186031400f4d379a6e046a735c4cf035539a60ae81809ccf020c4854087810e007a0b0c1611ad2015434143d183d607dc4d5412b87a235a402c812a9c9713f472e45bb9c960acc2d38e5d151e28244d58e5f01a6060c0f582fd055618bc10285ba9ccb0a9414d869e810b021400f4e6384221482730c7210e4612ca31bc5d50c6d397e1388a089cbb201440484b29cb713744a04d87842214bc6c34e5986ae135a72bc20f003d39560e1824b0235394e23481169ca301bc08b4e4f82b6022c0ed469f9aa61a7c1554e4d83d607c448c4e4b85a60b444b84e4981060482709c3151c25391e69b82fc9c8b121c2c74e4380961a0a720c1f703e225522cbc48b05ee165a2a7c54f096538fe6af82029c63138c7184e3d88ee04821afc08306bd38ee08a8bc89c73035423b811e9c6f06143434e358aea134c15545478a8e12ca718c07503393896162823a9c0f0504102823a9bfb148c2bd845d150d365e24083a89a7b0b7c69e478188de1e02425c1eb109515b61618d9684d3014c1344539808214e2266c56d0999362623e8d8897f311f45fc438188c20e0209bc049026d117e15c845e9a8b12246a24dc7846238926c9c46b1bf9017602e83369b2305646e34bdf88fe2f7a6c4c355078a0ea26c2c2b103e20bf26abc31f08d2381a6a2c2f3012204aa6a0ccd701e6312a698c3ff066d01a6107806898770334698468981ba1a225fcc461078a126a5facd91023d2fc60908ca301592b2e23b80cf023d21366ab82fc8f0310546a3468785da35121b3c48b05ee164a034c1d903ba01a46c44229858636146cb402384520bdc17582cf05ea1e0450c8367004638c450d847f11be25e443f808308ee04842ee85cb109a2b2c34384f3142a38d41c0422985ee0bac46f82cf05ea25e443f80830f02286423b81210bb6174c2ee85cb0bb2182c17889e301aa0d9c0118e31143611fc150829700de0e0450a8117017e038c3348229143e104c08080a3143a136c24c8c7687030d541e28380959721344bc88df10fe020c34380ab142a0ebc1aa8e2b07011e061b3802305d638c450d847f05ea25e417b88df10fe020c17889e3059e0a8414b80cd023617642ee860b0b9610a4114468790fe213450e858d877602aa114c669143e25e446f887f0106126c1d783c5142a2134055806f00ea045c49680bf036205040a389b904de081c15b822886cf0bac71884651435008e1758e3114361194011435f819a046a196c0ab0b8a171c69a86511af60482011c2eb00460cb47188a1b04bf11fc0d1c5490b1d008e1758687142a21fc01183bb1439008e1758687065a163417b88df059e0bd44bc887f0106286423b81210bba172c2f082f113c60354084829701c621345658a15015a02ac625802300de01d408b892d0642068c631802106be0d9c61d825e8b1b0bdc17588df05ea25e443f808314320bc44f180d51c62286c23f85710932038c2c785350b1a2f6c6c983891a81163620c8a16865b0bac3438a1509b238c450d847f05ea25e417b88df10fe020c17882cf0ae213cc27e858d109a28741dd832d143211dc09086418bba0e6e2db8510865b21fc50a8a1d077621344bc88df01060f943c08453070e0e5c1cd8bf508222f945fc84c3065a080c0d18dcf0c82062c01083270bca388c5f847818f021df41e684b29c6710a424d468785d638c450d847f05ea25e417b82cf06aa11841e28e331aee1a1c71584f30936213471a8429143138d646f887f010611dc09085dd0c02071c0be807d125938ae71583a89c670f14230835508fe0bd417b8571000a000c0498dcd066e37fc24d44e989d2190a718c2f705d638b2717c4fd096538b624681329c57370402b83a29c5308e40618180909b2134714887f03de2872714c1ed03d6224a426c98b109a25e2341c2f70d05389e14982d105fa0de612281c286e30dc41bc84529c4b02cc28c4d79809a35e21b9c373063d17ae02485ea9c4700ac25e8da69b77004c6dd45eb898e17aa710c4790241387e14283069c3b19e42474e1b8a92101a70cc4c70665385e14483069c2b0bec3c04e1386260e8a41dc52d0b0520e641c884b107607a4444484b83ca07b442248399072215c0f9884a9b6f133c6db4e1186e60c9a707c95b126e16744ae4e0d8c3218ca705c13d0276075a704c18503b9381e1928d7700f701ec08b4e05889a112c2054e0386aa0e0a700c339068e2daa6ffc3f9074937f616685829bf70f2c20c83de9ba311ac6e84df9856207946fc41df8a92120c2c941db83be0a840ed41258a9204926fcc17d033937de0ac82668cdb116c3364df582b237ce31181d89be311fc17a8d6c9bdf17f40e14deb858219a21acc35900d937a60378198993f147464f4de780c617d40cd4de59bae071a6f1c4871b2937862a585929bb716c430b82509baf177c3014dd582fa07a40ce445f89c6117c2bd4dd1859a19a26dec28f045536e62988582886710cc1ef415f82be371a338c0010ce136d60a382389b63083411e435d86ba0f6a6d6c15d04c1356e6ad82549b470b2c6cfc4630b05367630c85da9b2f051c11d4d8980aa007a6c2c2a5035535ee21a836c9aeb081c0314d738306) (q (ReplayFast.packedGroup 6 0x17642fb85b11c0e39ca352c0830c5a046c10680c90476058c5d24613821205f40f382b90ad20b1454e8e490bb217dc6a785b11c620434088820514e208ec0a0861307050de616283790ae20bac6a98ec9058a04b41bc82eb1bca15c46a98def0d4a38d275bc6a71dad38d638682eb1d891a960be82b9058a0bac18381e30ae2354c29180831d421a9471a84dd0af611743ed8ec49c6b0b14175830703c605f40418ea10cb60b7c08482b91bfa17642ee8d4f0c0202fc0e38a8309e611746ca8dfb09062a3a6fec2df06be37045048551151d37be16282eb0e7a3b2a6f2c2c505d615c46a980550e463b121bcc12d06f2317e6c6890c86f301540968ec31d7e079c0be8ebb01063b7c1bc8a9f15362fbe6f28e4886f3020c75d80551d8605f40f381090a460b1415c8379041a2fbc2ec85dd09f61a9c30081c3029e098c62f8d4f017e2a0c2a6845d1bf62a3a62fc2b909ba16646fe4bef8572020c0be81e71c92048408d8a9d085a032426e8ba50af6053c6f786a486f33b0c15c856901063aec0be81e7021218b475285d90bba03341bc85b10c0208140e1824d17de38d42764bef83ce05f475d81c709e6148c22f8c5f0cea2fba62fc55518bd2fbe5ec8bef17d2038c26e8481080a3adc5384edf810604b475d817d03ce0b9431685dd0c02071c76e8a9f09ea2a6a76ec12d1d760b94316808302fa079c084856905723a94066837906023ad276dc5df05293b6615c85b09daf15ec22e88fc9dab10b42bd4ed3884a0c6c1ed843b06d518b6724835f141917ee0ce8c970bf610fc316836c9da307ac0f389349d67020c1964671829e098a0a9c2df02120bac15d8569057205f47508d950bea13cc73981c7028217fc759823a82a3054c0a8867080a7014c06f4ecf840a083403182d913d53b3639187211c5d0f7e1e483de9d9715c46a98ec49d93203c762445f8572117c3558e309d8f0b641708a0c9d430b7c69a85fd0242071c2368ea09cab34d472a8e4914193b162978e2e9d87255c4ac859912a93b060f781e712a90de62ec85dd0b6218041bc4ebf9d5226b275dc2df05c2243a02ac0551d76364a75ec48b1a910f7e27d83de9d7714c402a4ea389b2374274ac43b07bd2fd623b8bf49caf05fc0fd81aa8b2f15bc1b3848b0b2d2a161738306845b0b0c1008283060e051c141820105860a7c1508a84839b15bc161846b1b263744119822d039a045a193c32706ea00cc0d44e43858613a42b7846b1b26374427381a50afe08c408b454f890e35b42c984fd0a9d015602a8e4305d60bdc0994e439b16015417f80551c860a8414f82c31cad3a4e1e685450a5e398a72bc1471509390e180805497cb0f2c5fa405580aa357c5f28d8a9c5334d408d4d3f80b235125f2c28517c92e96106826080ab0a1c02a45bb809a390a0aecb650aee2d8202acd3f0b760b0c5f287930f1e38a40a38055041a057411c80c5174901565f2813300aa38a65f28d3f028e05e40998e950b761e3c3c98e93174b051c1618ba497cb34fc1618306974b395c6a682a51c51015602a8d6881472c7c5d280a317c9015602a8ea29d732c7c587809916b93ade1aa83ac9d6b2f8433a8c449d6708142d84e93809a3a4a74ac14705863a5269fc2871a7d1146155845100d93ac600280929d5f0f4c2294ead89e6378a754cea913553a967528a089c5f121c7178d6c9d57166440a4ea98b3226ba753c4fb1bf53a962cc8a0c9cb3060c72c4ea380b21a62095cd8b06ce152c0954d3f840234fc0994e7d841a39f269fc5bb0402362c3c7879306ce051c2aa823f021a34fa750c4f31ad9395e03c8e569d3f00b40d44e7d8a96098a0e4c0831c9213d40e485dc9cdf13cc6f445d189f6174272bc2c3021a01dc72b8238950b08e40868d4c8b770be42dd880f10160b0c6c58a85041a0bc46c38e9c950b0be46c585bb1cfa26b41698a9b03ee282c746813306ce14d42a48a9101a63a7c5428e6f02093a7e2e785d30c2a18cc4264a8588322a1274ece77096536b606d8dac9cfb0be473e4e698a960d9a2ddce7d0586051c2dd820d04f208e406280c31b16169c2b882f10a9620241558e6904c516ee1618d8b0ae204cc17b83671b0e14d42a485ba9d37093c07f4107884a041a74cc0790351351e20c8d4684a717f430a81c50b12094a74bc0cd04a93a5603c802f1a9a0a9411c4e9380961a62748c4791b353a3e04180ac9d1b397c13885a7141504ae24582f702553a2e4d6890d06be282a737c06114b1379627a8de4831b32ec642818d1cdd3a2614682fc9c7b38f40cc4e878a62364a539c06f00ea045c2348a729a7f18fc1b38ddf0306133c69f438386aa00e41c14a6b877629aa742c1871cb10cb61dd845b065939be56f8add1cde08e2741c35709fa135a72acd350106395421b81208b2f352428a414b829608e20b0c14b047d04ae0b0812b0b2d06c615081b09d0339440574e7f82b2098a034c29f054a01a273ecd5f1b1539ee1b48ce09cf30a7c11c4e778aea060c1554e55821234d42fe8e5500c5392623c8e489ceb152c645463b921618ec45d4d4f858a15a42fb85b11c6208146a78a709c970bdc2d3863f1b0e392a739c4dd02fa066a0e4c6010391399e73389aa9ca701f47294e718b4e26aa6f4c4871ad9353e11c8469028237a408b408d9a9e1772043c08d010d34de69b82fc9cdf) (ReplayFast.packedGroup 6 0x29ce1758e1692af147c1e78216921b1e4c2d088088d1f07ec0ac82ed0d1d1c1e03281788b1b07bc2c6438383de0e0a274c2cb09d11a661ca86988d570f440f78a408c27184c4eb41cb852608140e546a5857a080427f46a385a20b5c506418f831e018a321c26d141118961398a448c2709cc52045f58582170e17381ff1c2d14f623386430b06139435144ff85ca12e613e830688a307d476089aa87070b7c3524379957e2b042d8435f937a275c2d089da84970b4c1708a44847b3b1c4b882dd135d08c61788e74845f09bc13989ea830b06144f541cf9ce226020e5c263029e07120ccc29304360662091c1590c4637dc0918686831b072c31141858b4e28220aac1551c1a0bf20b1c2db1c71058606a847704aa367408f415f8c1a176a0a8c9db0b32275a0a5c4ff0965036e04884891a92181406d84ef09a20f1c1d440019d0e0002095c4d1075903fe006800300fd036e6a2848906aa0eb422984010971035e23c82e3023d030e1718e208003030c06b80011cd2362a06bc0c3026501562718a708003030c162813300aa00041798d8b0ae2361c0ef863f03a2073c27f86830556083c6dd80e4818b0b4417e40c3800207fc02a40859c8224d40fa8a4080ab0a1c02a407b9946046a02ac001058a17d402a820d05da14f403d880b101e04cc309808480f717d402a800100f604cc0428d5f01fd021606d820d01ae0bb4162823d018a030c088810d010a364409181270d0e0aa46a44085803e02140c2845081ff036c312820d058a0bb429e861281b70bb409d8e0b02462e9203dc5f500aa01ec00040d781b6057a03dc20d0f261e3c6c8814b0266058c09180d71c6e007a02ac5f50002362c2818055000204ac4ab85f51486282c1688e41056209c46c2862f01fe01ec108880f1016170c0b0407b858a08c4117807b031903fe2fa812b1486282c168805512ae09c46c286330ba618c42fb8e4115ba2b8456f81330562203c40585c3058a0004155817b030a16c41bc8bb714e602fc06280c3010a007c5f0809516ae03fc027824b194d04ae2e185f5000204ac09981510a060a946b2800082a317d46c5407b89da12a4118813f058a13c4234807b1ab201a408b412b8b8617d4162800100aa14f4099835f1c8204ac11e823b018a030c088810d0272054427683831b16122c6a480390a4a021470183c7013904ae02a8e4100020b1429e852309da05441c182ab02f6117c6c5848b02561aaa1c1cae115d2137472f435f82660b1449a8a4109ba07d41af8707047a08ec088810d1ab22efc03a8383144d1c1e49a87930d5714bc355435f8f1e1e4c162835f047a0314061870686bf24d452081f509ba1e3c3c982c50a7a148c2768ae9055605ec0c2814b1c9e117c00f8a31144e030c22e84691ca20d7a383c0851c12076c69f801e8d5714f4259869f0f1e1dac0f8827115c118ee2ce88108c4b167440a45c38bea170c00041618c4a0a9410781dd011603140b04625858a14f425946138a5e12ca29ec5750a79181628084b28beb000415d8a848bd30b1c6dc4597840a325a051cd530a9d027675c80a3012a02745dd454f88d637442cb84cf0c7d14962dd806480f711a4162807a80030a1c00044cd879e114a0a5c2c5018a052a196c4df065910fe2ed85d302050cb603a832c848b0ea41ab84b28257352423487c68217230c4d78e9112e10006162843f0ae200042358dd102160bdc31f8d53099e165a000c12b0002203c21f813306ce18fc162857105ee354c27e8dde8257000421f812b1c9604ca0a8c5a712a905061788de0825710fc02a800102a22604101810b099a18fc1018935058a11a46ac82f71486290426e82b9130205f42b48ae7197604ac6568e6903be27ac16c8247048a313c6f38c97028201bc0bc8d79022d133649a8a431482137415c817d0ad20b142788a2715ce01d422f8e31177e148c2fa810d1d9e08f221fce870002362a1bcc2c500de043471e435f85720674355857a82c70bbc6d641539db639220a8ce4d1da22602085c0010265034654f845f14e9000674382c5025a184c175830703c60d7c2a7817d0002243404182df090e365427981c70c06177c6e08e8b0aa22a42000c54f06be0154162861305d60c1c0f1857106f204b45f781531d5a0004106823b02c639f2000c90b09ba1c1c38582b90ad205f4162821911ae0b640e385ff0c0218142fb8eb70c7639cc5f2807100e6050425d8205047e051431288fd0bd210fc0858525099a00040a8803b01a2359c6b48ac482a70de4309835f0a9e0b14175830703c62fbc15c856902fa042416f81530bb216c41028d4e82a70b7c6fe812108da054a6a7c35f0a9e05f415c82c50c260bac18381e306f22fbc75085f51c6215c411d823d17ca044408684d909ba0e0c5384bef81060b1409682eb0ae2354c38684871b3238ba5f2c23b055605040bd819a8a9f1cf4162861305d615c46a9812d13362f942a7897097cb230c06682db090e164c29a81df13461c8e23b841917c90d7e02a82c50c260bac18381e3025a246445d8ead17de0b7c04180550e4615c46a982ab02f6071c301854f0bbe0d7c4934bef842201547664613825a01547618613135a243454f8a9b03ce05f475d86a581062fba309c12d1b1a0b1409683791d523aec02a8ec302fa079c15c856902123b7418386130d4a)))) (q (q (ReplayFast.packedGroup 6 0xb5c10f410b849e047a035c07105f2094c03540d185da056473283d703b101ae03885a100aa364c296806b05da15bc1668d5300e20be440480d10246042c04241238002275c15788090a5a056416b82fd0c5e34d4091890b0186020430281da82470a042aa812281a300044eb82af1012364c29682ed0ade0b346a9815905ae078c17e862f1a6a0e0c4858479023e030c06480810c0a3554068438385da15bc1668d531b2614b40fd846b01b63742196c0dd1a8901ae038800100d60cb4146c5a105190cb602a8d930a4601ac03885a106590d7e0d28202865b0f4416b800113ae282454182af0573081c10fc2fd043e18c2146c64313ad01ae038805500d60be4129c0010b42184a035c3d10002364c2968523059a3744235856f05ae0be41af890d0b4204cc157880515060bbc17e80c10c62182c115820505563a74269806a833f364c29682cd1ba211ac2b78203033e06942738133022e0bbc6a982ab0426031c00584b2847b12ec6d3421f8c160304115421d81fe009a0dbc1b704a1082e1da80ae841303046fd419b8bb618640cd41c982fa0ad42d8419b840e09bc74b4095856e15ea038c055012a01c4099410b8c0a1a3a068c2811b2101c61668071040213fc6e884e709d211ac00085c3051220ec70b82a1064e397408589db135e243c0688a0c821708f40858479041207bc27a8e490392066c2ef86b10b1609243b6876b0965082639d873d0965066e144819b19660a240668c450cea2f84041899313360c6c4c4419b92e227ec0f784f501060eec65e8be1072a32da085c7090e1a12ca038cdd11b260b34235856f0b86066c0384073878e365a038c23d0a460004038895913b62a744d7890f141a2a1c0fa82b502fa081c13780c11caa3262038c23d0512148c000856b041201c4105810b09ea087403988bb11fa235c15a817d018209bc115860900c62b0c5798dc7099e01ac155410b92e224644cd810b056a030413785d90c1608aa039c20900e2082c11e82890a463b0427a821d060201ca10ec3831c920a340be85d9128e249c30580c104de08aa039c8d704de01ca035c06b0312045c0028015018d082e149820711ae0e0c4b842098002275c50482070411066e16685c305ca12e40f1819b12b2205454e89af121e2a1c75d8083065a066453a419b859a0b9425c81e30ade354c6c9852d0512170c6e884d90a4611ac000819b09de12a426784d309a20aac10282130412086c105807180022484465807112c9086e2e18481078e38ac12283a3022e015c75880c684170f4c229846d043a13d4105821a843b230c4cd89a313260b8c565845b01823a9c2ec420b8ad63aec10e83bb0416020c1c18e4917e205f42ec8947129a13ec22d80f71bf5082e45d820b11f9086e2b58ebb04360eec10ec94100e223d210dccf307262fac04188bb11fa23d4105c2b502fa116c03a85fa841315ac00089551356399c4eb890b056a05f475d80c302123b6a0cdc56f1aa614b427281990e1a1cf44048e61070506662b78d530a79025602a812d012a374423584e70f1e1e4c0a8c83b0965025602a812d1ba2364c5188151012a04b43c7856f1ba2364c235852d01b502565208a45130213d449a817d040600044de89eb040e0b7415a80850ad61364291822f018208ac03986090c1e18442ab85fd04a6018c2fc85d5038e2bb46ea80951d350546096878f0ade37446c9846b0a5a0b3400082ef01b626f449a82b5010a29142b58a410f1e1e4c26c856f1302080c0be824b09ea14f42598a27099e134c03a8aeb0b2e0aaa039cdc9197901565748d8b057e000462f85c305120154100830709fe0b3c03989ad13b22a6c50580d1810607bc066826f1d6901ce08480010ad23aa40a88ea5010618b415b8207019a09bc2ec85db0b62186412881b71d69015615f85c318be3b0c02a8a9f135a2a6c038c17d0705015615f85c31d86114462f80010ad23aa40a882b902fa3aec041819b00aa01c42cc819900e6034453a85091d4a15e403a82070bf501c60cd805509e20afc2e18ea91d763b0c0be82b9000205442b484510512317c0848a7100e201d422f8e3b043a325a0cdc2bf0b863aa475d8ec302fa0ae400081510ad2114462f810908d201c40398ea5040e16c42ec862c80e70afc2e18ea90002054404181990a1213740be82b90512042417284ff00e6066c2e385d9015a03c408d419b82fa0ae42b485f70b62086c739419989ba05f415c8569021232740e385ff0c0617dc35385df1ce6048410f8ed480e7166404180730a4e2a1a039c1990a9a01cc5d241998ad204240cc811b0242032421682650af608146d541998bb217742d88601040a19c40e140739526195c0678c5d0aaa059c133407198be0afc2e18ea901063aec761817d057200040a8856908a20a240848a9d1006201c72485d90bba17dc2d88601040a081c1058209038e070c75284f909ee053c172826104c6153432b8abb0332086c037807300e2066c08b84e11b8a129401d85b29577081455d82ab176e2fa426984ec976f15dc5d2c55517d92ba60968d8a95cf3684299405580aa136c72d405580aa255241dc2cb10752b7e1368e4695bb0a0413146ab87a21aac4c0415584da05520c2c185141519ce00b8011012514ee339853a958b09b417e4ac184de095255fc2bd040229ca542c2d91ae9) (q (ReplayFast.packedGroup 6 0x28ca0dec16502de04e42fc816d0c0606f40b885750ae60a8c2b78571054e16cc25985ff15b618242ea855904c62c0c12485fc8c13182457245ff8bfe0cf42b785710f6a1ee4307c5990f7917fe2ff8afd15c60a741518559060e175470a45ff8bfe2b622fec7790bfa1dea301c1bd02e204e40b685b30bf215d42b984b30c062adc30785590ba9183e5538609853a0a8c1838e148c072a942ffc2a3054e14d412482630ae21dec2b787790bfb16643b945f98aea15cc2fc45eb862636ba0dec1bd0b662bba0dec171155217f4578833d02da2b8456b85eb037a2bd22f5c5750ae214140da85ea8bfb15d42b981390bf30c4c25945d58baa2acc580833d15f517562ea8aab06862bda2eac33b06922ab22d9c5750ae604e418884b28b2f064c6d3457b8af622d427188988af7137c26e889a808f011c1f6833280c70b54157820705fa018c31742c7858e118c6dc457985d6164a2a7c0cd1b3609bc21f437b9a760dea28ecceb19be0d245b545098b3a297a280cb5906762d6a27cc449093513de27b88930762226227bc3bf07722932272c59b151513861de83c3111d1356150830689732e6c2bb8b9e8757115423783ab1bf51296232811680d308443028068893f0b342a7446d8a023a12012c0250041117e2408dfe88a3109c2118a1685bb0b744b6443d85ae0b4c168897684cb0a5c1324439883610843eb443188e211cc2378908885b11c4239883687a30b54565405980b2371204fc083093d026e04e809b012e027c58b40a789021022052c0a7014a2c2202dc05b066d091e12383d1014e2c8a1e8c24717ed0e0e14f829704750de600a800700fd0ba60308104857300cc6bb42ad88ae1154511411182223524736429588b2115451a428d8846107453f42839092216c0f2888c84fb2c5c5c9836916f1083e10782a704223aba12dc46906f9001600280030125094e73d8cf084a3175c08f42478136027c5c8422f9956091c626421b83d22d7c07b8c1683d332e45ab80f918210716222852080c70b7c0848062837f121c0df84e50b5d06fe29e8ddf052e164a0ccc3d71ba1042e08584870002219c0a08877025a09bc418814110ee219c10382eb0b2614d417581df02c2229a085c2890215054669a8d9a80c734d430a8063023606fc128410b838a066400088b310ce1b4c36b88af10ee086c418859911620b0418382e710aa042c421846b1ba2139c0a8410b89ea11e4084820705ba15ac0f481c902fa1abc2ec810a84370ba418382c1045d07160cc800109fe0b041294199800222cc096883108f20424100884303fe21540be82e1115e13d443382b50ad6078c0cc8877040e0a5431585b10bbe1acc085c5ff0b16042c0e24199840207fc0008867025a20c412d82c105ca15bc084884310aa05f445982e1056a15ac36b86d308d6364c6e8852d033213bc267835709a60aac1028213052a086c2ef8acb114d096e0008253916622bc117c5991161073e15f84b883370b6c0cd418585d6322a0bdc27d0506085a0aac673057212ca05bc04b1d620192006c28102b2188c3434001801a000402a813301470afc5394071859211ac0388dd0800300040068132800300041c1801d00aa0afc17585711aa6121c27e8ddf0b25000602a82eb1916015415f820103fe0bac000828d0ae2354c2a1825305560e0c26a8189003238ba042c1491d310036006805506ce0bdc0ef8e6900020254228812d030a096c11780d30146357c355400d80aa0bdc0ef8e69001a0b240008095025a0d9c2b880b7055605ec0bf86ab045e0f42006c0551cd200341b382f703be11440968085012a00040c2825b045e034c051c55b1889025617b8571059a028a006c05508a204b4042800d059a0d9c29a8001019239a4156842d021e06141178d5f02aa15a40e785a705b224d44de84dd02fa081c12a86170bee1a9c0e483791ce610c41138094801b015400682f700020d9c05b863f0ae20aac26a8d5f03110036006801505ee39a40ef80e487a3032429a818504b60f440aa8569039e169c16c89bd040e0adc12a86170c3616c43338439087a0fc420c8a3082ab27644d68a4305a60abc0aa43d194822a6c15983d088a31144164812d00aa0d9c2a1857105ee354c2a7863f09fa38bc72e880f0b4e1e4a12dca8f1472169c54840b784b602da228c055025a38fa117c22f1d1a26f2216ca0907a329044eb83a385a205521c9c015001e024a1c1cde300a90ae66dd801901250a361188054816f02dc129c51d042d092e103816185b6058210fc2c91ca5067e0418bf081b70b8472440d1858213fa038c1a5022d01ae157822a80ab01c417c800100d6276c312807100d62a74408881500aa364c6e8852d01b6087c4d78253059a2a1c6e88d930a4607dc00089db055e204440a819f0a5a15bc29e80d0843f37446c9852d153a07dc00089db055e204440a82f904960bf431885f7043e094e27384b2843f374426c82cd102220544ac8dd500ea14f453a419f8d460ae45064123810201ca06dc001153a07dc09182f9026607ec6e88d930a5a11ac2b7881101b5048e6c985231ba20b3423589db055e0be44d782030496069417e81170c6202fc305822b040e067c506406b80e20004035828d00aa01ac03885a11b26374417c8a090246021429684e71cb9048e00089d7040e0abc5418d930a46) (ReplayFast.packedGroup 6 0x2c2b2806502f206f40bd41fd837a06aa0bdc4951a9100762a984a90a3a11f431584430a0a1a1c2b784a9003a12b417382c11bd613bc0bf81fd055605ec183439181d212641c8428d862a0c44234807d06fd03a614680e88723154c1c8851c851b12c431585870b3e168c2fe879881d312c431580e90f7a0486090812d0519135607b8c04891707dc056428d8242122c28e828c89870a046fb428d8986169427b41a78576387a090c4e108e613542438e2d05d605042bc81df0a6a069c16f81210d7a1b446cd80cd083a2fd469a842f1c39069e2438e2d0af214d46af82eb03be050426a84e108e6175c39c872b1a6a107406782db0cf2123c2178bf482431354239857101060b7c0908d350cf219cc28e81a7091e0a342d284230fc113862468133057e1c4c24685c300e213822ebc2eb0462357c30844f78b561e7a261c81b0b521e6200cc4870626004c18a8019098513862d28718891313dc1db84e085ff15641b34233818211546fd41cd85ee077a0d3c45908ae1f3a0c4c0c10a9d024e2eb848e80e301c42748093003212a40c482cd0ade007400584ad1d0e053410b82ab05120c042444093802600646e88071025a024c25484e90312136423582cd0ade007400584ff05ca078c1558205041a031c08b806f034e1c4c36e87430e4e1d743f0810905be020c0be82b501822ae464b41a79b2637443158071025a0b34172856f08d613a4005801d003212a40c482ab041a031c08b837700260064049855f01d21be43d687350d8e020c21183c317ed067e16f819e80e3374423582cd0ade12a400e84ad09de01c411981170342069c0e684ff042e0aac17f8489802635a40058706839b3744166846b022e069c11b82ff039908de73c83068467374425484ef00e2364c166810d003a002c063823704661222038c01d001601c41808e43018d18262b88ebc8bff031c08b45ef87a2033c21f45d585d6077a2d9c2cd022d14ee13b86a08a57119c2f4451d8ade11ac6a444d58626004c18a8019075e121c261cd5f1b6512ee23184b4896303a420d8497096215bc30a44b18f6a1ee42ff860e891313540d4443988c619fa20dc47d0813119424d431788f6102213ac62104e903a6005801300ca03a211accc3067a333a093c53b0bdd044625d82230bce1a5429540478986011a074c311062617543128439046a147432a864301d20c5c30484b1003a004c005801901e2186c20d80df024e0444063441b846a182407b841b06260c442d9833d18550c5e25c82c1003a004c18a831701a2059c1e3846708a6160c24084890aaa038413340e98462190c11a862d0caa182421c801d0026199c07480f10c35199e175801d00261a6431f46438a3a10e400e80130d4616ac33886430c5a08c433386a70c7e0bdc34cc0e50d311a9e00e801301d21bd406a861a8d471954304851d0f32168c410827104621dca32ac51d05121954343c6710f32168c41046718b561a1a333c7650b561dca32ac2810ac2156c28e801d002618b41b380e51b26186c32a87790b4a1dca32ac0cd01a61c1230dc41b046a0c4c1888c71067a3192304c41b046a0c4c1888ceb067a338a2fec4a90aa617d4282451d8c4a18aa20dc23506220c4c1a1841b01fa147220dc625051217f420d84250fb5106e2d5841b0c8517f625484ad084e39722becb9d0aaa16245d044398bfa186a11ac625046a155421c85530c5615f440d85a9030a1e622bec5ab0b4a06143cf4553895212b425c8e5d1d56203a25cc4b90b3e166c40d44b990421694413443986220c4c11a85d5087235242be8dd0887310e430d862506220c4c2ea8655046a15542b08b6f0a6212e42a98ba1090e0e443338b9d063616243e94553803a002c18a831708ce13a4229814d16a6031c59882210eba167c2438760897308d421c85310ac22dbc32a8625003a002c3ed875706361f1c274814d16a608840638b30887308d431285550ce210e211ac6250c120f9421c8625046a12e43f087db0aa616943f3455386260c4431285d5062a0c5c2338453090e199a25cc61b0c4a0f1a11ac4b9173e19541ec8b310c120f94312801d0016031c256828716de159c2a9820d1c4a05b411a8b5f09fe0bec3cc87930d0f167c3d244b986220c4c2ea8d930972121c339c4691a9112e632a84a909d612e2304c6550c4a0c4418985d50c121fcc3fc87d706361f0c34384871a92119c33946878c4a1fcc3fc859f1001182618983170d5a189432a86090a9218ac35188210b46166c321868710351a8e2d5859f0b4a190c41386878582119c2c1460989021824333831b0f8e1f2c2cf87d28ccf1f8433387da897312e46c987e706361f3a21cc4390fe6105c3ed46738b4a1ffa338c313062e1ab2333c59f0fd91956312862b0622109c5bd46438f321e342cf87a50c5b121c304462b80021b5a312c6250bfa0c4418985d50c29189618883130baa186c30ac315062e185230dc3130622186c5bd8b8706722e4230dc3130622186c1a0834719f5186e18983111a0a0cf468b461788fa384a30ac4970926114a309cd3b176517f62fe83130622184c5bb833f16f1184e1a2833b170917f61a485fc8c231cac374816303be1ce2304c313062e386a301c65506d517fe2b8847f1a9117f6189831106960d0c67c45b3984a03dc6714597896e165a153ca890b3a))) (q (ReplayFast.packedGroup 6 0x37c3ba80cd157a16146af87448b0b07ac031457b8b42205a127c5270af6093c2ce871a849f04ec6078011003612a406f86ed1812034c12787010a9230d22bdc52708ba004400d82d50972169c25d87f508fe12a421485490bfe037c24d8515871a103225dc59d0b4e207225ac0cd18110dbe06081d18e92005c3af85a70eb1005e00b855f1b25005e2a982cf1ba2364c166836f08c60024008801b018e04bc098811700de095c0e884b50de21afc3ca80c1002e07bc39682ed01be1d8c066857b0ac22ffa00bc6bf0012004400b8bf900fe01943be81a500c22caa25ac523059e0abc25a86b50e1e030413981f705fa18c4305806b040e1bb425485a10e3512d62918463096a01bc26c837701820024008806509761b2428a86c2897709cc06082af059e12ec17e81f70bae1ec225dc27301820b3c31886330c16174c0358207020e1d9c3d887a705da07dc7598730820f018408341d18d9a1e1413982af0fba07dc17e86350b9611f424d87a9075e07421b7c4bb025e1bac2c28753019e11dc00d801101c20424231856f001212bc1d784930ea2031c1e983cb08322b3c2298353059a374408b84d906de01bc336874e8b0b002400d80c708c611ec24d80090022005c3a882cd1ba204c408b874904ae0ddc35d874f00fe06943ac81f70e960194030831b16b115ee13782710e91154e2b782cd1aa514f62d1859d101509863af82730f35029614b82608143081c560409d84da092a04dc09d0136029459080a1174d14ee2bd883d108a136c423443988722d0c62b80f7180510e621c8b2f01e2306a21cc0ed01d62db20eec1dd0626075a1d2c56908ba189a1acc3a506b228242a989ed0ede14ec4b982d30b4616a421c8a11141e23640df846b059a364c4fe81170a46115c05f8a0109721814502453b86b228242a989ed1abe168c50843a586b228242a989ed074a127e2d48a0e874b0d64504806f087223642a989ed10f211cc2d18a11093e24a46af8973074a027a24fc1150ede12b221cc3591412154c4f6876f0b4616a4508849f141d0e962a989ed06b228242ec85f71bf213642d48dd1141d0d661d288790aa627b43b7812f11b20d6450782cd0a7610e423f84fd05ea25cc0f580830a7a171469a85848a7b0ebc056806113e514ee09788d90aa627b4508853d06b2283c29d82c7136d14ee23d8359141e154c4f6812f11b20b541d2887908ca1dbc1398a01093637446c984d90a4614ec6c284ad125114ee1d786310ca213ec5fc89fd13e6138622d8ed286b3154c4f684e106b226dc2a989ed025e236416a853b140a280422e80c10a4e12e229dc47f0aa627b41ac89b704e60acc09788d905aa0e9443c858503be34d417a862f12e607ac17e43599402154c4f683a5025e14ec46c82d510f211942ce849b14220d6450280e3019e106427b85350b1e164c17a897301060e545ed43598ede0d622c2c2d507a228142a481250b1e25cc30880830192046a29dc47f08f6161450843a590f211942a989ed082610a45028a0113e60f2c030812f0922126446c810907a211dc06785d90bba176c2e585d30b6a0ba408083ef04e602fc29d8329136e283c162856908ba045c313806f06a60e9404082fb0151154e2a981311411154e09688d908e6154c304887885530aa42c94553825a23645078131141221e422c84730b3628442b882eb03be2814067841d0aa634d433c848f077227f423483551abe121c22989730b260f2416f853517e9184623e840d08160e34222849a8c1f11cc04f43598a923a4c1ac44b99bf612e45654609859a11ac3b78443095a27f44948d3d0b8625ca302c5490a5a0d6625985fe811305fc03b808906b117fe241858e8bfb15846c945d780c21094598458591b214f650280cf0a79154e04f8d5f12e5151e2358dd1095a13ba21fc43f023d14ee163853b136d14f623c82e3023e176c2e9853d140210944f9453d8b3a168c5078a09058e26dc13981030a770304500451d816e2f6a28ac31b084a309227ec47f08c6164c1548d6c89ef033c39144e18b3a284225cc65f0bb512ce27e828c8963000436944ad859620ec33484e705190aa633484cf055112a62a58bde888f133c1464251879611bc1f7406988e60944247400b801601a20dfc00b037d110e005853c8743002c302414b8016052a122c00b04890e460058e2e8117002c04540878016021a1bec00b0d3d0c560058dde8627002c6db43118016151a0c0c00b03010b9e00585848553002c28a428d801612ca00fc00b003d08de15d82368347120c0d1427784ee0a3448f84db12450a3627184dd139109de4e5892509be2772120c065005e045a090c007048101c6211894a8017002c315812100e21a1a0fec47f0b1d01c6005862b00e207f20c8c2e50321096e13b8d7c832309dc0c841fd824212e20eac2e31595074603080ae837b0b0470b4153821215ac171815280e30b0400585c300e105ee15481fc8017002c30b8499096105e623585fe81d3391c1e8401d857614ea00cc2bf0b85004e239848e8017004c31581210015004e00580e90932006424a86088017004c254800b07220c4418a8313003a111c1be84ed059a0e9423e862b0a0a170c343401d80160e44254831506220e8412d851d09d9004e1c8828d001712a4282839101d20c4c18a801d08fa0e940ea81d10026) (q (ReplayFast.packedGroup 6 0x114c1e9800f016a0cdc08b8dbf0255154e2d385150f761edc1668d9307c609843b4873303da3a1c135874d00aa1eba2a3c477031a363c1e8453f87660eec3624515825e145416685a10e3a098437381ed07c61bbc6c9846505f20c241358d57054a1c0c071820301a6311a297c5a10dc9098617a82608a2b169c38b43a381a60e8a27ec463093513b631c85b91b7a0bf225dc47f081112d609786b6895712ac33283ee89670b3413044af88f20b8c5658419095d12c656587c0895b11dc084830f061a10641d284ac88830424187830d0882178408f44af8bb616d40c644ad8cca0632217c477031a19ac2f082cd04c20b3c56543e385e209820c6c30f0616033c1f7400d82b20a04176800d031a07821f0c3e1085e0f8a255c30d061e189a250c3c50ced112e1768df480af015c19b4229828e34cc11481830a5e04e2223c2eb0582119c1544443878a373220acd2307da31f21fbc3f714b6169453043f78b3e166452c43a188fa0f1429f4391827213bc275852d1b4504ae267812a84bb134409c400980120972154c00905510c5600485d68623002422342e7801212ca152c00909590a36004854684d700243024261801213f2005c0090015093e00485f8837f00240df4245801217aa113c0090885063e00483a0829700240a54179801209120aac0090721022e004808a810f0024043413f80120c5209ec009062104ee00482e682730024146401f8012007a089cded0b05005e04a8132802303bc07d8c448013005c00880090592093c09985850225005e1358011001212ac09e8139002e34cc6a6807d09d501561578556802304ec02a8011082904ee09d80119abe004209dc4b100aa112a008c4ed094212ec02a84ed044e145425d82a500aa12ac00884af027e04e40bc8017058608ec0c785850a4602fc6b38155096a0b6413086bf0f361bc43c2808308ba04ec06684b917ae2f643c482490a922f72130c4af095605542a985a70e1e09841fb45538dbe1c5404183f68a2b13b402a84b10aa616a428a45538f3616ac40b44ed84020a9225dc4bb054a015416484ed082a12c2250c055094113b62b882f11aa512ee02a84a9089704c42504303819a09c469b42a580aa0c0c10182a50262000420ac4151046167c40b44158b4a166c40e42a5854a080a1fbc271019a2f62181c20300aa1b7c18183f70af61b8a1fbc59b02621b4a152c2bf0af50a761fb845280ab12ec2a983010d7e09ac369813305ee015212ec2c10885096612e825905550396003800301c9085660e80eb16dd077617682a5042a0772147c44b09d9094620a825084b70b9412d417b853a05ea0e5c28f03950a2e1458e26848b120412243a3855e0e8a0e7c2e5039d175e16082eb05530aa46ca41858a6a06122bdc13d027e15c417582aa8abb0bd415544b58e8a1cb42d3873e894312d425041798aba15ec3cd85a502f21e3a2bdc5a70b560a1c00b880a8abb12ac25788170f2a16a40bc8e5c844f1dbc11387628aaf0b5456f81628a7b09b4103806a89db11341cb84068227044c25844bb84d612ec2768001059a161408944ed84d604cc25dc24f0602154a130c2610e1d044e08987a10b3e1e521b7c4731a7909ae163801683a3183c041808c831f04fc09c82c3047105e6143801681cf11cc6cd401b83ca0bf2004c1d1050e0024127801b03a21afc2ab80170da604cc1b380558b461b8a00dc1d1050e005c004824f0d7e1b4c6c985a90dbd00260e8824f050e005c09980550e3e1e3c07380091b261e6a004c2870e92005c3c781330012006c3c280c70182108c293859b18661e842ae836681cf0a1c2ab856306ce1e84073859b0f35039e3a480090036154c3c280c705e60304211872d03ce305a02ac1d1049e0a1c00b813301ce155c1b38055022716ac2d1881c81cf05e40e8824f050e005c099828104d6364c073853d0b0a0bdc08985d70976063c3b782278b4e1dd20c7c4ab09da093c1b7813905a2081c17e862f031e089a25dc5a90ebd089e2d48728831f12ec2bd822715a62b445d8818f191d175e3aa872103e2077c3b58011003604e407287ef01a62ff461b822718a114f66c981d1050e005c29e8d930b52168c411453d8c76202a0bcc1d1049e0a1c00b8133021e161408681790a7a20442d488228b670b1425245858ae20bdc6a944bb897633722bdcc0b1752065c60c453388d616ca1b7c53306de1ae40f986d88a671afc3ca81f50e3d05e6004801b02f114562d28794897712ec0cb8195192112ee5da8193178112d625d857b104512863cd87950b321e821b7c1f103ee1c92130c6d901061cfa00bc131002d093e14481d18276002400881390e0d005e0e8824f002e098425081cd06de1f8a250c26103a210a423d824f002e004400d8d810fc6126c2ce87e90952152406f85150b1d0986127878483a307441278785002e04bc13082b7049e128425a85a70fea1bf413982d5159634d431782fd03d6357c39b44b58b4e1b62250c12f002e0984127836f8b3a1fa2130c75f04c21e6c38a86df0ff60abc16a83d11a6a18bc17e81f7102d093e1b780090036031c25780170a660044232812f03a2093c3cd86f10a4e12d42508c0901c210a461984250ef9128609d80c9019e1e2414084a0896b1bc4008801b01be12d43b1424f8022006c139824f0e2a1b7c2bd88230952) (ReplayFast.packedGroup 6 0x9ae135830d80020792135c26b061a0c3c6af8314861f357c54c430d84d60794186830f062a028c0f182010b4a07944d2894f06d7183c04182df02fa17743008ead038d0c562d28a96861f1694482430d920e269c54a8a990c1e020c16f81ef05d617743008abf12a205f473781c68617033403442378542051c6a6810d046d09ae0f280010323167c2cd8a9480b3064402c825a83cb09ac42981e510820c3c442830b06d506de2ec85db0b6218640db430b861a0a2e23282a484d70c3c442830d062a09ac17a84b3115507961878885061a0c542548875072221941368207055e0b440f282fd0c6217dc305828b115615a40e4810906150a2e1578d931ba2148c26c822b051637e21c8c30f110a3a1c1b5c26b11550c56456830f110a1684454430f82620c320aac48702a90c36453830d110a16ac454430d861e22b4186818d11550c3e453859f11510c3645385a51151066e0cd8d9a82ab164c2a18154861704bc417430985e63582135c5a71151071613581c505cd02b62a28138802702b4009842e851701bc05f85328027004c21384230f5501fe243846b0ade06fc6c98dd1054a14b412e826b08a60f4c00a8007016a01fc299401380260e442cd801307220c3418a812d05161bfc2388309061e11546c9852307b613ec33d830b091d0a2e08484710ad6167c3ef8e87051603043ad431580260e442cf8818861b004c1c885a300260e442cf879685230e74208418d88d60c52009c18d015a004c148830d06d6110c3f885d50f21110e22185a50fed110e2ea85a50f2d0dae3fe85d50f390c36056830d09162032186c5a7015a16a44034291831a004c41280ad1026169440f4013815a0c241878d930a460a4440987eb08aa0f6c40f84fb0cf60c343d186e5078604b4009871c861b02b42d58812852302b414884ad08b21fc2148c30d015a12ac258836b08aa0a443f884470f210dae6c9826b1b26148c187830909560f6c27d867b012a02b43f8844306d512c63fb84ad84d6364a255c7bf0faa1e1c223c483088d110e6c983c304d61b3a1b5c0130e050c360568309061e0c341ad8dd11b2613642918291088609ac3f887d506d61fda22cc5ab0fed110e1ad8291015a0c24187830d10261fac40f836b87b60edc3018660852302b414887d908b61f12148c45508ae1efa145c309061e0c3422a8552831b063422182910516033c22c429188860634148836b08b304b437f436b831a110c145c0ad02661e1c2d485ab0b46206404a87ea84ab0a2c12a430b8d6e0f0c388429186160c3c23783ef0cd617840848547023e0a441b5845708b2035c3c387eb0f7e1f942438446862b121c18a4443831a02b43ec442b99060c84299440f8ac6160a0c6c18d072302b4217418d88860f940568309072206342158af8831b110c1c8818d07ca02b4185842b15fe103c55885a30b3e1ecc03084aa8723115423a856b07ca0c24187839106d6196c1ee80eb095a02b4185842b095e06cc5c344af9bba0cda256c0ad06120c2c2158cfb0d0a2dea255c6c1025a1ada221c18d088612ac25680ad0e16169438844ad895a16942d4812d0f2d12b605688070b4e04b43c844ab8e2e02b4406812d0f3a122e2d588188887110c245871d103e16ac09687a2891711542378309061e0c2c6c980950a460f6c32d866307de034c11886ee888702b440980950e150636056830f061a042423b80cf031a19ac2da85e1023e0a443378455085f000436a40ad826202b21c8c30f061a15ac23a8628815b110c1c880ad0f161dfc20b812f0de612bc25687a3085e1e72221c0ad02621e1a1c8c42907211106013849d0a650e46056813108820e443d184430f0d01ee16c80cd010601ea221c0ad0efe1b040308425025e16146af87970de6193c39785cd03de3a3a220c131015a11ec1d784410d261e0a220c131015a11043bf4391815a04c43bf8bf90f060e44220c3b50d810e4609880ad0d8204c40568bf90f0615ac3bf830f061a04bc379810908f20e442c286490c52116c3c34391815a1dfc212878686d70c3c18584aa82830b346ab40ad828204bc1b580ad17f216842d387d107221f321b5c413025e0dac37b854708521eba1b5c36b082604bc0a081f708fa0f0403085850a2a1924327806f1a6a17342458081088211841aa83c51ade0e046c48443081e0c445578da10b4e117c6c9857a888302b437d842905aa12c21b5c1410a5e02b436583c508c219fc20984290d9e151c25a41418282104c214853e828302b45fc87c8815b0dac2ab844108fe1ecc25d83af0db605040978d5f0ee21c443a085b9019a018404181eb00f701ec05645c98642320c2524441825e11042e4836b0fbd17261b584250f6511062e482d70ad60dac3ef871108f20c2422d830f061a0424314865b07ba19243d9830b088203ac36d83b5069917261b5881e8b730b4c16a86e68b0b0c241858061069915ee3fe85470e2d155e214841306d614fe3fb85470a7d154e5a883dc8a7f04bc388451580c20c2418580af069a192c2e4436b8b42145429f85a70aa60dac412847f02821ddc16a80cd1abe1d1c3708061010601ec245436b8aa614fc184830f061a364c6e8852309b2155c1b587ea8aaf145408c835b07210dae22d836b0ca6197c21283da87230b34130847f1ba2364c2b784650a5a0e4413582a504ba))))) (q (q (q (ReplayFast.packedGroup 6 0x24415e85c3091212341e3807901220e4c09682bd09fe19d405b8005088e10e203cc48d078e024415e85c300f2122404885d507260af4223830705420a8c0bc8115021a117c1ab81af0a0a0e9a0d7c3fd066a009c21c4079891202442ea8393057a111c18382a102f201e408681af19ae33bc617824701da01940268c74835f1234211842707ee29420bcc1af0be613ac2538178888f0a24048439384020242002c393000a031a217c44f12ae0aaa036c01f00ee01b2185c63905f90716211830a81230244184842f1112167c0e2888c885f16ac2d188b7038b077c14f81a30a920712184c3091112169444543098b5616a445a42ad855a16ac2d185a91541024604884e9091a0c2425a82ac8613024427485ab0b4616a45508551039a04940ef8a0f122226c416781eb0c1e154c69a89dd0c5e0abc56242ad855a166c2cf8a46855b29242d28a4a812338b40488447055a0c242cd859f08e2291c5198a291b26374429184d90846123c33d865109f6138450e4309839a29242d282cb1495024604885a90b4616ac2a98e87154107160e282a4812338b42d485a30b5607344ef8a8b154215bc2358d931ba220ec273842f136602441798d45031e0c242bf80d9042d10be0f582d3085e297a2abc9e713ca0c6c4f145539d26152417385fe8a8f0134206453f91ee167c47d452f914a167c45044d78ae205fc2ae42e1843e11a403e835505c112d60e681328963020c4bd44ab8b5229da223c3c3077228a2221c42311490e762228ad48723135c09c437f82fe07ec0d442e1864a0dfa16ec2e105b90c561e6840a861b05fc0fd8084860300bc29942a9879a1482042c2c9010901de03b852e83fb115422b8a6883a306940dec9130b4a24520d2c59b0b3e24420d0c1a11172169445b41a18b36167c45a4153835235cc0d640d1801e000c06340b3816601ec16b8131061a0b040f285c301a2028c000800903f902ce03d82d708d637ac0598533034a079409880010602078c18682c10ade07fc0d082ab040a06f4299806f1d0e0e4418a839d03a205f41e18a9713a60ad40a941bd85ae01ec2358301055102ce16b80b30bea01ea059c0bf05ae04c4186807b03ca02cc17582e5000210c47438443078624144e98a05037a153a221c431062a111c69a867908861154211848e888729f42cf8a8083fb10c40fe8315088e34d433c853f091e0f860de859f08462a020dec42314f902ce16b807b001206f200ac015016630320dec1e505ae04c40de807b08d60aa41868001062a0e441f0836f07390f86536859f14dd0e764d2859f135107f60fe839d151d06f616b807b040206f2154c2c1090e0aa2186c12d05af12d422183e1061a01ec0f281bf152e0b5c27484ab058e274c52a842f14f9110e1f0830d096a01ec0f281f7058e06fc25843e1861a12d403d81e5059a28ec231856f058e364c29689bb145e11f41e2835508a628646ab83d3078235bc03080c1001e02d40138b2e861b110c25a807b03ca0c345368a55058e274c6c9852314fa0c6c21280c104e60f842e88106861b079403d84b508860c34166826103ee0b1c258c12f096216844ea8a8114ae10be157827301820bf431b8106861b110c25a807b03ca0c3421789a505a60b1c03f812f13a62a5c4828511855e036c69a862f04e60bf2217c42f088601ec03f85a114dd10be22185a100f612d40f2830d08c60b3433484d9077601fc4d48a8108b604bc484842f00ea0a944a94443944a28ec0f2807b096a110c2a388e5051624cc03a84ab0776357c51f808d010211f4231856f1b26374429684ef04ba04ac22983d3001e0cda221c1e500f612d4186897f0a8e28ec51288e50776118c1668443147e036c27a85dd0b6e19a426c8510888728ec51288e5059a0f8c22189e88a8f04bc25a45439b0a18c42fb8ea31bf114fe22a845714c514be03c801e8a2b0b3411342cb88d60a920a5c5430295061e0f0818709dd040e0608102833b01d426f819c81230b2c179817f060615bc0488d4504b2063c0f044bb89ce04e225ac1e5000212d41edc3db0b56168c54b44b58266025403d44ab895607c40fa8a3a895724cc0fb894e861b0c344bf81f713490c360f581ef14750bc628984aa84ab169400041fd878629aa03dc07b03ca12d451e81fd03ee2a520fec07b096a28f40fe89a71abe09520fec07b061a241c0f284b5147a09ac0fe82559532168454a41fd81060b5425d82f1140e09c406681c784aa046c29a85dd1a6a07f4300862f09e6071a25dc083193614d412a84a9140d095616a8271019a046c2ee85db1a6a180430c862f04a912d6098826a860715cc6bf407b860601ec6af848a89630b5c16a89088027004c2d644ab80261a5a181c07b03ca0c0c135448b8b4e167454b4303825e169c1598905134a0b7c041859d03d62a5c254830306b111660308bf0888f027c6cd896e84170184105407b84d604c403d408d811a030a03dc30d04d628ec03d85991abe28fa03dca3b03ca23944bf8599147e12a44f48a1903de01841e0807a888707bc1dd807b00c22862217c083015617142e38d350ca235ec04f430d825e09ae186842f04d61042217c26b147a16ac54a41c79d12071a208c5a50b5228ea1edca3f0b3e28ea1cec3c3077229b21c8c9530b3e253a135c12d04d604ca18ac9050b3e2422187c3151531) (ReplayFast.packedGroup 6 0x37446c984d9059a11ac2b88457002a11cc0c884ef09a6134426782db076e04a420e80cf091e01a433c867b059e198c3288591055614d41f8843b06da01bc2998d831b8d04a67438d83137628bc09489e885b715c451d841d019e121c6f4858f08a60b3c29a83c917e9064616580718246115c00a807103aa0c3c20e80cf03220edc2d2806905be357c4c24191824601c4187801503aa033c20e8457046227b416d806902f30ee41844071802a1234038819106ba0edc2d28abf09e205e411880e306de236a1aec01500e206444888abf09e20d7455f88bd09c60054246823101c60d641b7c0d3078e31da038c457002a01c41db85a501661074067806905be0b6c1188d5f12e901c600a80b300e20ee41188359090e15e429a82db09ee2282038c01500e202ca1aec3b910650c3e47385a511d107562088a3c80e3107422b846f091e08c40384191920a16944834123802a048c2358d930a4602cc0ea8191149217a41db80188323037400a81230166364c29182cd032210c422b848f0cf219ec69a84fb1d0e0ec422b8acb05be170c1c941d58b3e005409180b31b26148c0c8843108ae0c3c1dc88330ad604240ea85d909f622841e5835d0c4d0c3e2cf8d930a460c3c743836e841313ec10443bd818212e200cca370032270a1d8c8d10412240a1c9c9a1041225aa1b7c8cd003223fa187c0cf05c601a20c8c41d07c1048e187848d06160afc0e880150322033c20e845700d20b7c17185c302450c3e1dc81a083230644187435b81a6033c469432d81a614dc6a3428d8a4e0822141c1ed03d622d213cc3351071096e13c8db08417034c067882881b3051c1bf401981820a4200ac01504160bcc2468019039a15bc6a2832d01b2364c16685310a5a14641be41cd839a0c2a081c26f0205082e24681330033006400a41158b3e04520fec46d027106f62468d6b0725062605f8db0825311cc0c440718cf234d46cd8358802b00542ea8071025226642cf8994825301c409481bd13660edc002885b123a01d426f81f50416263a0dec4570b3e11c44ce8423000a215c48d83b9091e01d433d8dd11b263a1c32884fb09b2148c4b3836d01823a52094c07100e701cc091c9b50b4a26ca039c59b0b3e26c2038c0150baa01c422a845703fa167c5324071802a1754039801500e2227453c83c314d2108c049835a80e30ec400a8073037a0374038807506de123412d812d1ba2364c26f89030a5a108c146825d0252133c091858c80e3001406e807101260a0a1d8c07301ba06f42b7801508d604b46e88d931d0e10b4291852d0a5e110c4368481091e0974060867b07be114a0dec073037a06921adc12d11f506f60028073002a06841ad812d03790eae2718aa08727257c12a895c86b70dbc4af85a512b90a0e09688c084b704b448941a594f2169453d4073802a161c2cf8073034a04b429f41a594ca108c44c8489012506262118188829f053c12d407380e604b400a4073802a069400284710b3e161c24480731ba2364c24784d90a4619ec32884fb050623fc27088ec85070a0c04984e111250a0e297836f12910696002859f0b36161c0d0895b06de04b40d2417989b6137c45f4073884e05e200ac01500e60a0c0c0c5ab095501b60c0806c833b07d40ce4229850e08a200ac35b00290cd61c983fc86170ab46c542ef800a02ca031c26d00c50a4620e83aa8507005403985a30b5612b453c4015802a0edc1d880730b4616a452f84ad14b903761dc833480e700540398a2901230ec450e4073877a0edc50a404788ae115453240159c5a00540e682ac802b02440e680150b4616ac4d94015839a02442b78485091a0b4c2d1800500e6090c17780dd0d12153400a846b008e0a42039c00500e621f44248283113a09c4158845705fa110c45286311d0e364c27d886d0616148c0608432808f0f944258203078e312c5ae8cd909461a6c32280471a820fcc6664091812207344c3859f130502466e8846b012202542b78485091a080c2778357099e10bc2298451078e34bc1f98cd703ce20e216ec2dd13850c2e436844304e6123c1858680885f24dc2cf893a85bb167c4df420b884e082c094c4570b8e172c328867d06da10d42474073800a10bc1fe848d096a10f422f845700e615ac2cf82dd126e260c4f6807502fa37446c984d90a6226fc10382b50bf501ce2b78005090212344c3893b06de23ac6e88d93059a11ac298852d051a097426984cf00e604a4229445f9452167c516443d891a12d4156442f800a123425a843d055a16ac2d1895d14f226cc508807504e2150a094c129085d111e4ae84db12bd0ff61fe898303ea245a1fec1ef03ce24da1fbca2903ea24ba1c9c1f7109607c448d408786020cba00ac46b059a12041808dd3010e14cc266835700290c060168300800b0e4c1658004872717540484005800a068219ac8b7076e2272183c5c1026d044e2b78dd108d6044c25d42bd830639aa0a4c1491d3d091e068849c846f12341fb8a5d0b36297a10dc59b14ed01e603c84e5151107a610d81e901fa03ec59541af96be03d459d417988462942002c2cb0009024e23980930c1d04562d28a12800b00140488285072608dc0d34085982e32e40768c4c80f316942cf8a8c800b0244002820106aa120410f8469057a0a2418382a10546021426680c6800b)) (q (ReplayFast.packedGroup 6 0x4b40e882bf0b8601cc0d081e708e6067c0308236814309b4062401980fe357c051848d0206073416b83670a6a39a41848115003216ac0f583a3047d00660518115091a040c0e682d7083a11bc1b385351cd20064234811d0b4a27bc00d80d305b20f2464980a0823b12340518103039a0b5c1b385351cd227b410380d304de0b64116830a822b09ac16d41039c5a028e0968abf031a357c2ea823101c602cc08a848d023a095414480a3118e236c45f817d01a609bc20e82b5158e2b2454285cf02062402051c0a303c60454246811d04aa175411880b308de121c6f1857909e614d40a781c9033625d20e4c60f01060b7c0c8414f833624aa08ec2310baa02cc1ac82890baa038c23784870af214d40cd8911117a23142b480d304de2b1c0e440ab8156328c08e41159abe04542d2818d0baa079441a885905be033c56585db090e08c430c857910f614d40504115957e357c422885702fa20cc16f82b50baa079456585d909f604546c988a10a4608ca08ac5d503ca20cc16f8acb0bba18042ec810905d622d42b481150b620d6413f8d830a96073c27981e303950456084814e818b0abc0624069822a01a2112c205030106ee0dd85ab0449086610c8046837706ec4df423f893e27b2116cd5b0f0106de46785a51199058e14c826480ab058c06a8109055e01541368207036d08964e085a5137d086614882dc837f11540df421785da37ca089c2c90225075622e828c83470b540d140bb8176085a0dbc2d9036d07166718cf707b230720e1c4dd14f5068e17182df130d053e1038edb02c504f649784db127101e62238944800b3a1c10c800500f2357c1564079858a08642e1800480b32e845a283ed170d00762af823e802b344c1f68c64800b0cb40028071002e005400e81e304623a1c00c83e500b207440d082df1596020c0de813d0bba05f429a8601029e070a00ac32d002e01c400a800480d301a450740159d0e0dbc0e883e501c60052034c59b1421005674381a101060b7c5658d350cf2176c2da85dd0c0217640678285083a08b40de817d03ce00540e1813d0b1201e4084846f08aa09440df80690cba0f0c124824d15422b2476c413d85be13dc03c40e789aa2d1202cc20d05ca0aec10f8e77027a016200dc571090e0892002c0051d0e01ea002c0e700360014038401583ce372a002c5d5000a0b7c23980150342020c0de81e7046e0efc22c40158a560052073c01b002e005429585d503a1006e0388017038a006c51d85a91d0e2a5200dc015052214ac2a881df059e075407385a9141e11cc1618271019a30ec21f8d35017e18bc10f801b12b5039e29581d50522077c0d1855113da13cc16780e70bba1804002888904f224dc0418dca83ab0c3c2d48910838b16ac0e28e8703a9071600a82910a5616ac0ef82950b4a28d4167855113de0c3c0e283c306110b0e2118a88837f10841614071872601c44b485a512cd01c6038839312ce167c0df896a80e30ea417c8393002e01c44b143a9872625842d5896687270cb4743807306df0bac0aa432d802e38b216dc9850b4a260a10bc51f042d005e19682db002e1234096809510be270412a89be86db12340d0836d0b3e09544f0436d93be166c4ee435d83de079c491432d85b6005c09682dc861728cc2d28a3485b70b6c17ec2f702a90b6e096804705230ab4233829085870efc24742b18b56187a135c5ab04d50a462f482ac84d716a44d841bb8b52277200bc5ab002e0be424682910b4639a44ef852b008d005e2d48017116a3a1c43440178b520be424681bb13ba168c00b89de83773a1c17c848d141e26c416881eb061607341b3826b0a6a11bc20e81bb07962a220ddc27101a60fc433586390c3a21320dcc109019a06dc08d81bb0372376a148ce690615072610382d903921aa2074c2d501d1086e10d829101f603f459a4291986203dc5ce421b99ea308407c8b72841311d419640a5853202920afce9102be14f20d2c453079a063a0c8cdd71b950546317843702a106061398d4b024505e60c18e8281bb015c1d440d98586036200cc047003205e40c880dd030204b40d280e70bb616d406684870af214d43c08a650b4a299a0d2c8f70b4a23e20c0c18114561694514419193fa16944ff41798462011a094c0d3019e235206ec01500f502461bc80ff01c1011e00c804714f2005453781a514d2364c7438523139a227406083c30521011e00c80470b46117a023c12d02520064048859f1b263a1c47b852314ca011c06e89c8825300642cf821a81bb0b8c1de4091802a02ca00cc01508ae006417c85a90b5603740488367012a14d454a8e6908de10741ac80d30252123c33c86631a8e2a22094c09502f103762d585a305f212341ed830b08d6364c2f4852313be2a2c06080dd0521048e13982af05f9024600c82f91c59006e15882d30035006600a8071024604a404a846b1b260f6c2f4852301220edc2cf8018812326fc51980c101220a42094c01502460754246830b00e239a409485a513de034c0bc83670a6a10742378457091e19e43318d47146904a600a812303aa123418580711cd20d6406983670a6a1074237845706120ee424786790cc6351c5194123825a01c60918071031a364c2918457002a04a447388e5076e11bc20e848f1d0e19ec464820911c504a60918071031a) (q (ReplayFast.packedGroup 6 0x41401f8131145100fe04e810b020a0b1c53b806b007e265402a8105025e12a409288f6813b015401f8995020e29b40828273055e03146ae403f807e29e40838a6d020a16740848a7711ee0b1c085810114c900fe0838a6d00aa04142b882f5096629dc159817d0a6a12a409789fd11ee09c40b0809d01d2081408581f11a8600fa092c1c713f9041e0838a7700d6041409788f700aa12a409289fd038e2652083ca65020e0b2c4a14107820a0b1c0858273018204bc47b82d500aa361431985d3020e2932084c12f020901ae2ce8a7880ab0154419812f04590156084822d003222d42b4806b03ca07fc444859d116e12a443c809d00aa14d40be885680d708b40358131111106e61e780c680d7006445a81b910f2167403541b9821209cc16a8019116a0adc2b482070b3a22dc09288570372018a035c551116d00660ff888905aa04241668d930a5a22846e88523018208d445b815f10f2006431985db0246030c0f1824d04a202040ee401983fe0b3410781e5021222241168d930a4622840608235116e057c43c847b085213f41d78dd109b214b413982af0c1a197c035820504a2006432c8bf91126138444c42518ade0934176837c849b08b423182a504f108d60ff822d059a364c6e8852d11120424254826110f2215c03184bb1095083e0ff888902120404450410982160424116820f116e3a4c173825e841f07fc1268888821307fc08c8d81058a083c0848878841f07fc11a8888821308b416388b51142079423b810903fe22241e885d907960e941a982d509ee14d420c82b304e214dc07485ef116e02fc23f817d041e09e41438db4846b08d445b824d845a167416388b4846b12a411641ff826208b20e5c893131607ac50e415182a214045af4151846a0d241a18cbe814300fc05088bc807f253c4a48419007e24f2080c41903fd00fe06781cb02a224dc1e885db0ba60404060803f108a0ba4126827112ba12a41ac424d83960b1c11fc59d12b5040623b80cf0796054449b83d10bb616d41f785d30bb213ec0e585ef020209cc19e803f07ba0b1c22e895a82a304c40e540a1825e072a031c0cd0142054403141ff84e603042f740a383fe04c4051423788c21a420c8c2df010606446e041c38386301c62d80f7168d070e0e18c1f01d62dc20e1c0f101da2cca073c1c301ce03f407d8b2883872cf462c80f917fd01e603c823709be070a11bc3ab14f1073606780d311b1024e039809301ad042e01f88cd025e0732002c005021508ce0028876845b00144574227800a221a10cc00513e1084e002889e8413001447e41f3800a28c20f3c005133507460028830839f001450d41cd800a275a0e5c00512a9072600288b0822f00144d14105800a29c206bc005116502a60028a5a813f0014448403f800a07244ef803f136e3a442ed85d313ae04c44df8271019a21a44e282e9084a273a01fc00513ae02a4214846508f6126c1d788690392277c23c854d01ae032401f8329139e27140308425078a272418d834d0c9234d404f84c312cd035e06b89cf084a271206bc0050392277c06b85db0ba617742e580a913ae119409889bf085211ec24d83af10d2045c0828101017e00144eb84650b3a277416682fb1d01045e03089c48153001443481c913be0b8c23c89d708ca04644e980cf159617742ed85cb0b6a072c4df859d13ba15bc1668dd11b2614b44e7841909ee0f2c10483ef0a6a16244db8281039a04846e1811700de073c0e8896706be195c0f5808317c22f5407b80a883a3188c1768263042609a418881e0839f09642698138839b0ca429a852d039a099c1898414839b0014194852d059a21a44eb84650932103c4e2826700c20c4c5a483a7009611020e5c0050262275a0e4c00513ae04c44df81c9059a09841f18967136e21a40e3c271019a0b540f58083038d0726434800513ae04c44df84a9136e09c406689dd05660b540e489d3024a259c0f580831a6d072600289cf13ae04c44df84a9136e09c44ee82b305aa031427b8967037f14d40be41bd94a6168450b41bb85da0b240bf8303031e1a3a0dbca5d0a1228720d0c8e90b32239a0cdca3d0b3228ea0c6c5730aea04e20a5c14b02fb0bd464d414b829637c2081c39907f100060028001000a221c08188b0829f0a0c42c411d948e24e426f8a2a822b11f42294093800a024a081c0050205044e2d3859d1225040e2d388ae818b07ac1698e471b81028e002800110a9024e2d088ae80e7001400040718a9a39fa034c54d15b9011e0bf8112802f002445081f1129100260fb81f3107d001600b8009000a0ab40238e870561011e0048005002e0862002c005002e002403f81ba802f00140388069008e01cc00482c10b86005a039c009119a167c4684071831a01a6023800906da06dc31f8503002d011e02382c10b8601a4004807100e6028c2cf83c313a211542118092814701a43078d350cf211cc00489cf037e2712039c18d008d01a6004804710d2167c0c6886c808f00241b68abf00120db4039800906da01a4023835d06d501ce6af807080d3002449185a51249011e00488690b4a21aa00cc27309d900260048019055a0b341138046801301a400c8009008d01a600c81a1008e04b40e8847300e606f4177821f0d4a107405f854f00d101ce00c81a100e60efc11b40738032) (ReplayFast.packedGroup 6 0x6c0c0847b06e20c7a10ac05701360792107c3e507d6016c625414382d20a242ad8143041e084e0ce82d6841f072c0798373049e311c104c01b092e0e2a0a1cb67028605461f283eb00b62cea0a1c38f01b62d5458f82d7071a011c5b181db038216244d04037806e050c0c3813316b20dcc0a84143806e061c0a8813316b20c8c58780eb16c2156c2b08b6702862d9201bc15116b6156c0e58cbf0412384401b80f91829082666a81cb197e0c8c5dc80eb19a2158466981438a2615dc25b81430bce1a5406d852882a305445ae8187199905460a881af16b504a609484c103820cc2075c0eb191a06cc5a682090396321a104c1b3169a03ac646832501f2302a103c12f000106ce0758c8d040e322409981b2840f01440bb8c8500ca03ac646802f0c8d03ae0758c89040e2d340cd8021025a06ce0d98c86840f03ac644813b190e0c9460580f70aca3212075c19b01d600820cdc499003503ae1f38c3701d6006c214868481d72d340de80eb190e0c946054119840e066c2d08118840f2a642458a3e80b3067402c41ff8abe15f20f7c1310001077e0ef88e3026208220efc8ff03be01fc2d0890283bf169c48041d1985e300c1f48c28802b005467d4019869e00620e7c3510031072e1a4801883930ed400c41c7878200620dec347003106be1a58018833b107c00c4191882e00620c3c343003106161a0801882a30cfc00c413b867a0062099c33b003104b619c801881470cac00c40938126028a094c04103fd04662458a9480f70b5c09d807a81cf006418f8150808f01fc02384830852119412f85530a920a3c57380e68203015442f85a710d503f61a2801881cf011c0ef829f04be152415482e681b7109400c40d785ae37ac03d40c38a8a0c5201cc039035901860308018815302a404980e6815713bc25384d1053902a607380a3842a03bc0798b2c813f06bc07e80f1189901c60388018812b0ecc00c409381da03d40788b30811b0d94129407397460e345c44071812a38045b4834119bd008e0628bc306c22f1200dc0730001001618d80188003000411880228003008c000853506ce04cc01181850003008c11980050146011c0f28001025a074427b82128003006c00040478baa12d2011c01b0392035c2cc812880373a1c002c0050266001400080050125006604f8131003221fc0e7804708d20f1409788df17f201c45108d5f0046006c1708979066a37a464d892d09e60fd40c880b280e3006450e80470032166428a8a1e808f01c40238019143901c60988129008f027c00c8131142a011c26c84db1ba2287a023c019026204bc46f80711b26148c0548a21008e086474885d90202182c50b80c1040e09bc11582b5051624b2023c0190262285443f812f11be01c40548a2101b60bb404680c3010202ac02381988157374417681590d1e061a046c12f0262006450a887f00e202a406d8a210776237c05584f302320204347892d00ea07d40464119803204c450a8071025e21fc05480db015613cc0988019025e237c0548a2105c6162450b84f705ae04262a6800c8157177c3588019026221fc09788df0152288417184791b26162c29a852d031e02ac040800c81570eec00c81590d1e0a042618217125a03240f180750155036e00c88df14420eec4bc81ef09ea190406d40a9803202a2038c019026221fc50a83bb025e237c50f810912f207bc2cc8a2108fa008c0388d6d0bba13cc1cd4109803204c40848d5f1441042609880190b32287a054c0230965006604f81bd003204242d38a61015211ec21484fd112e0f1408c819c837b08d404f4109821206f404f812f04590426084898a837b006452f41b788f610a420441099abe06dc00c810914be046444b4109813e0f1400c809f037a298408480a8837b00640de41b78032027c6af819c8033006417c85870b4206da00cc019013d046e573856680e3020c16f8dc1023601ec06682268033161c09785a111da01c400c4101858e083a054ca5714a602a4510810114c206f62d38a5e815304c40544101815204bc16388f1138e04040988a20833b04bc47841198232293a0c0c44509f1048e231868d0cd214b414d839080e30b1c16a82f914be042c6c985230a5a294408080c105ae057c10c8071039614444c5407185aa063c176854d055e0a04225807103c6089208cc12300e6169c08c85a114c2071c6af898c824701cc0fb82d505f2118c16385a100fe271c15781230c6217dc6c981bd0a4603040c08293033a0a9449f423580fe08d46af898d0b4e262a11ac12f045a071e2548219046a071c2d38894846b169c477422d8952086447681c700a9089e2a88219844e278c0988218844f089c4fa85a713e5089e03f89f70b4227ca107c9b9040b168408541a78012220a04fc073013d028e16782d105b2089c05181a6825301cc02a409d813a04a44fc411588c20d5408a41ff89820c720eec055010b07742d385a111710046042801117fa03d460841dd9116166444641b183de07dc4be416182c206c461c80f3169d06c607a80fd1671058661e8c9501e22d4a092c12518e233ac0788b86824b049462a80f316d5049607a80fd168102566708ce9067a2db2049c227012a024a084c47b08c638ca083c5a11229041614b81b0818b339467883631791027609480cd11e501ae0898910807f)))) (q (q (ReplayFast.packedGroup 6 0xcdc00a405982d200d2029c01b025e00d40ac80e302fa0a2c0ad830d02120b240bf844d089e02ec15581d300da02d410f81690036113422482d708ca046c00d849900ca04d201ac01b011611ec02c814f024a06ec164812f08ca126c01a806300a60e240c684cc80c707ec00d814f0116119423d849b02fe076c0eb82a3070e069201ac01b08f6030c054810d006a07ec6a8831103b500d61bf80a9006a0e3c031408b803604bc0dd80e3021201640a7812505960b2405480b905ae022c06980cf06b6236c2ce88dc8117038c16b808b00c2077205cc01b02fa327c26b408b833a2d1202cc01b029e04941658109032a087c0d48493003607ec18682c908ca156c0b7817d1cae13ac2f9818d09a2076c229838f01160f3c05c81dd05ae018402c41a98836006a0cac1fb059205fc086816f0351053e00d8499029e06540d0c01b064a01f46b74195803604bc0dd842901c6042416b8125059615640be8134829f006c09781bb02120494165821f0aca053a09ac1dd00d604d403080cf1685053e00d842901c610e400d855902fa04d613f81dc824b0c34197830d059607ec2a0801b0592076c25085f302e2395a063c5a711b5018e00d8063018e02a200ac40d024a0b5c0ce805902760052035c06b0341010613f8041000104c66b7801a821304c400d40cb844e032c1128cbe81c3027c62240cb844e08940e58b5a811f04b45a0406980d204bc0f940699106071c0fa81df08f20b8c0308069033e02044be81df05c611e44418599146a14540fa818b144601d405785c5033234d46cd8acb13ce0424517406980c22fc2033c5991469018e1e78316808b053c0f581f71361010e51585a114f5010604a827f00a900be0028d10804f2294009c599114500060228207105a0004009889d095200bc4384013802621847438042802707bc02a88810026168444e4013840e20b444080411136004c00084a9008e21c40f28027049606fc427404d8b420152020c001009a22742548871008204c4440404d8b3a01160f788808027220413980128087167444d4041800200bc097882c805f00bc44d803d8b4e0152017c00109660bd4427802780aa07b403180139d0e2182008c1951619001e0188007002205dc13580fb01ea004c2de8c4702663122009cc150266304a003c031198600446678007031605dc0b58171197232ac07584c7009200ac25e8da70bc634e46d480450c0e0ccc626824307ca100a008c0510d0a12740978065004e05dc0b584a500220a6414b8dcf080a098a003c03d198605c4075802b000e00bc1978012800f305c098817101d608745de85b30a6605dc65c800704420402009cbe7199e010c0b880eb026a05ac10e849d177a05dc0338013197100f601e802f0a8100f66e984a5025e330c05b8041007a335a020c29b052e04b4667839f03b1001e232806116be11f424d8171006206cc66181350056001c0bb8cb902d600f4132803b011e004c0338be6800f00c40b8821d04f2080c0d98cc3026a00ac5de812f016e05dc0b58be7197232ac033804100260994032849d05320a5c003801101c201a406f4013995601340288c4d045e333c30384c70bda17c4009864501960cca120c0270481095e0018b5e84ab095412b41d982ea05ac0ec427f838e072401f419f80c2067a02dc38b00b500f60ba816b05360a5c0ec83950079044e0898b9484df32dc6708ce902ea09ba12fc25f198109ee0108025011a2ecc6708ce904df04ec5b641278b7e09242628513024d09b60908da484d732cc65a81331971099624e8027094909860248e1884af095c6834113822634220cbc197161d089e1138cce84bf2d7409d8ccc84b334b40998d2684af346409d8b9284ab0954096818516f9095667e81bd1711094e47280cd13d1044e09d81bd1a3500762b2801c820f0acc07482730b4e042a035c113020e01aa0d0c1a111d5094609d8c6e811b023468e8b970276342a126cd1119fe061c5bf40c5818a33c211ac23517122e6c0998b7c846b08d4687818719f908d60e5813b1a4104a60de81af1a1d03165b881bd19c90096010802500562de2046c08d1a0206145c0408d837a04a2011c0c5011a008a119cd291a320f9c63b422d852e35f2106c27b041a05b40b3838315b908ae1cf81f90d05089e5af813b198508960c3813316b100f614b803c843301840f341038206015a10bc0cd03bd085624c81e781b600145bd41c1830e2f2a0c8c13b17a106065898b1502662c620aec3871b42063a0a8cb83025a2e3a0a1cd0d1a3e04ec5cc4129971a04b45cb411797a604cc5e74037971e2e840998b82800700dc0a18151071e060419b805d00060e340948b1f16c62d540e081db1aee05745ac8191000a045c6c4899082530e3419b800300ba0e3c0e58d7717c6331c6628ca90996141c0944181806e05441c7814301d60e340f381cb071a0e3c1f281350ab6158410a8d89063e331c6628ccb1992132c2c484b703010856030800083cf079c5ac8323063e083e1c0801a83cf15845b283d502d205720c0c4bf05e105765b18b1f03b62d540e081e70ac21a340ae899e82a3054401b84af02a2006c23d8693063d05460a881af01fa2d620a8cb5d039633020a1c0370286156c1078b5d16ce03f45ac815104ae093c0c0420f849e06bc0e58cd91982095c1078181842a) (q (ReplayFast.packedGroup 6 0x1a1400180410871000e05d80190172066c19b800f00ae1a142ac855f003a364c08680d1021e000c1e9845306ae04e2001c2111cc608ec34e816d0be6026c001800106c20da45d6401d803200cc62980bb00ba30fc2af85590d0a0cdc6358c6d167e00ec07b8061024e30042c48d93021a066c6348bab18c617cc0008365000500660198109003a066c2ac801900b200840128175004e318c6238c6d0a1e05ac1338c3f049227b2013c033003a066c00c8021004a01642ac810902d601041338c7900a63102012c05905f605d46258c49025a311a010cc5718aa04b46294019804a157c08480bb016a364c16b80cf03be006400280208033066c05a80bb02120b5c06781df0abe364c0128559003a00cc013809d11f2117400c40278066156405d810905ae02d406781df01a6157c6c9845b0032236c2d3835880330f2c209826702c6009c1ee86610c9a05ac038814301e20fb400c4027817e03b4092815700e100962ac855f003a042405d8413016a364c16b80cf06b6077c47088e902c60f2c002845b004a19840ea83dd03122322012c64d1056072403081ce8043027447c82310b3a23ea00ec19b018615642af80bb016a038c118812102120074058810d1b8609a4059401d8066066c061818d0abe023403880bb016a04840718077006a0324084801d004e008401280ab1ba10096278801304ee15dc139811c804300cc00e85590286157c04680710462090c08480bb031604540358119037611dc0d1811f0bb213ec01082fb0092041c0208024804301c40628043012a023c13d8021044209d2013c0330abe01c41188109017605340b68115009201ac08c81bb05f611dc0d1811f0bb213ec062850d012e17cc01340c58216291c0ea8a32803b15642af801d04b6059411640c3817602d413640b39d0e083404d81dc806700cc18f409981a6031a019c099064a35dc0198141043e04bc6ac820e815b033c03540999bba02ec19b405980b2318c1288b4280b301640c281bd18c1025e287850b0225023e6118b2f027630a2039c53713ce16745014059811e2cfa024c25f009204b40de8b5a80932d640c28cbe8027004c001802784aa0ae4107800300260c7c12a4013815a000c0cd831f0469000e0138385071a01240918059012e2ad402d8b47065201cc00983190036066c5cd80db01ea06745b880d70ab6000c2c48a8b151a142c2d38b61060a28da02cc0610026009c18c801b000200140248109071a016402a4097817239142d7824480b3220c2d085a7114a228c061866880930224013c0130092009c02c8b9301fa01dc5cd40598026012401381cb037a01dc6944049956a06f45824027809201740458103004e2c941f38b47172601640e18559021a099c58d80b50166026410540598aca022a024c0bb0115009e009808b037a0ca420982330632012200dc059015a1a42009c027015a004c00d4027849e0c7c04b802700c2066c68780f3033a319c10481e4812f0c7c0138d0702520f9c633804981e21594062402796fa0c7c009c2b9041d0036006831f004d0036009800d1a5606f40d8401380920c7c07c400d80920e34722806100aa0e3c0008b071a5a0c7c6898005114a13d4428800d10e6025c02d80650025025e6408d45042d009e5d08b83033a03f45cc80b300072e8402480fb169603d45ba80ef166e043c1ce80db071a39142b085830006009c02a40039742012407d8b4b01ea2dd40778b3702de0e3c593810d163a025c0b9800281f72adc044805a81f3067403081af039603cc0f28d0d15fa08246364049809203ec07c8187063e00da07ccb8f01f2072c61683211a0503ee0188177022e04cc67680f501f631cc2de8c2c822f339c07a80fb18da16f461340499a4a06dc5d08175006205ac0b88cdb1a2632c4652812d0092131c69581170bc634e429c83fb17f60e540be41179942388c08b818b043906de692813b03630c7c689415187ae0b2c2f94143828605440de81851a0506a6021803e82ff05fc06541a58436142c0f441a1926216844a54195827e39120bfc50b022305fc12681330329022e05c808a804b144c0f1816d02e609bc0108111004a08f4010415389e205c40ba8152832b04ec5ce417f9a4609340e58b8a82fb096468a414586f60512021c17d008505a60d8899d03d605a20bec5a70b3228b20b4ca33000a00fa00dc2370035001e003801a82b7085400d41599b3e006a03dc07b0035048e091801a829f13f400d414b8b92006a09ac67f003504be1d0801a824b129400d411b97f2006a08acda30035030e2ca801a817b11ec00d40bb8852006a05cc47d003502d6097801a815b0f1400d408b8936006a044c497003501de24a801a80db119400d406588c6006a02cc4610035014e1248556806b124400d401f803604bc01a815900a6038c00f815b00b201dc0a5810d0179018e08680a880b300d4164816506fd014e186803502b6007c0c680530a8a07f426880ac80a7006c23d82c908ca114c26681b900ee129200fc01b00a610a423d803502b607ec186817f08ca0164044801f079e102c203838b0546358a02cc1b70035014e00d817d006a0a2c0ad8159061a042409782d701c6014c0328059033604d202cc1a1043d014e02c8053006a0424031816b0069018e00d812f02b2038c0ad81fb059205fc0c68115064e) (ReplayFast.packedGroup 6 0x5c411481ad00520b2400f82bd0a0900a6016817b1cb204e428b806d0042014c6d28e04803b000c08d8d7104ba0b24001811b02ea13ac0c185f302a6052431e832f0039009e001811b0596322c7228171052e0a842f98175035500960c0802503960642012c1c11799003e5d78b0b03962eaa005c0030236042401180010016003c0fc803d008e08c4012801980922d12007c0030236002c01181090031002e01182c900da0424001824100a2012c027802907ca011c165806b0082004406d800519f62fcc657803b00550026001811b016a01b41648023001e090400580510052011c1658009000d003e0138003023604240078019803215546c98012801f009c036800301160e1401e8571001e008201ec00302120b2c08d8012804f01b4001808b0592046c0848027008a0e341658e45001600f2022c2c9000601b4045811b004e01140148547048101160228e4505960b24001806d0116046c013810900250116164800300da022c08d800d004e00e40848059070e0b2c02682e7007b0024009800782ea001a004c0090b3a011200dc01b007a028202dc0470462038a02cc0b902b90006030800080af0fdc0004055817204aa026c0b91b4100f60f880008077020c000403580ea0002019c0af0001007605c83ac803707dc000400b803e0b240fd830d01b2051c143810d001608e2004c00103ee00ca000c0b9021200ec2c381dd0012220c00d80011d0e217c060842b0006007406d8005184a034424e803502b500ee004801b0002000c084888d0462011c0f280b501c600ec0ce831f110600146324009809a015400485a11149002601e8e87009a218c13982af00aa011c0f28059001203a402b4059859600f2026c04d007a006c00080031d0e003418f800501b6338c138827310da08c442e403d80aa169c45182f900aa021401e80030462011c05a887b03ca038c138841901a6003462c4057816a077a012c1090049003e1ff800e8073000c2b3403181720072012c0470425008e164814a8027077401882190023008c15385a100cd00360128281051205dc2ad800300220b5c08d800d00c2015c2fe8041033a018418f8b7b03ce05a40398d5f004500461448003017a004405a868a802315840bb828902de05cc030800300ae0044023801b0bfa01040ad8023054e07dc0334011808e0c8c044837300721604009850d0022383a012c2890ab6015402c80030172046c012868b003a0d9c0ee4059851205dc001805700b20b5c0ce811b0a1a142c00981511739016614480470bfa077202bc17302de095a029c685005100ae183826080530424136816b02e205dc16b819d005208c413380a5005615540ac80ac8057090c1338c7118ca316461e8c430aaa00ac303861318fd00a616b819d02d605c40bb817501c6014c6388c65189a30f4621812d014600ac25e8c7500ae17b42f285970052388c63d8baf03160ddc10e4057826e14e40da851c80a70b5c0ce835b00a606cc1358ccf198632ac25e82730056051200cc0b50212011c03f823105ae038c0ce8057019e0d6c04c801880af31c45a2813b18c9014e06780d311a600640fb820a802300440c9819680230044075404986b6094a020c1090063000c000806100a600fc0d480410462011c09a807b1b0201240ce863f06ce08ac5c885bb0a4a00c424e80e503a231d42aa855b01da0712029c003007e000405a8109035208c402380e3013a01ec6af8061033a2d1405b8bdb00a6169c25888e080a700041d78a2b11f201144cb8477033d012651185a714cd010e0dc80a6801f34c4007851a807721bc06a882a806b0184012403383d626ca013c32306420492012c027004900be001831f0b120442013c10905960194743856f00be00040018027040605cc0b38d5f005e0e3c1c68385024613bc26981e1052e0bcc1768583063e016c29180a9017e00cc0ef8883114a218c0af88728067036c0028ce301e23192017cd5f00063a1c000831f1b261554296800d031e04442c4888d10da229413980db000a338a013c2cb00be000c02a8027071a0f5c009850d01cd009e02f85fd0596000c032856f000201540d2832102fe016c013850b034e036c017402780be027c65981cb19710096084805f004a009c2f9805503ba000c02382310c7e391416b80e30416156c0ce80e10a1631f2013c05f004a13c42f9800300aa05cc0b68201010a055402382310c7e391414f82d701c6082c2aa856d033a058462c8c7f04460402012c02700aa000400984db0212222c012853b000607746af8179008a06541c680ca804f0094009853b000605cc10081dd02f205540238231032a04fc17b80e3071a0052012c0130a760dd41918105035a055410081dc80472a3454585a7146d008605c8452803b000c0a7401b8236000e2b2819b0abe364c0018033003602ec00e813100fa356200ec35501720374097400380ee066c0014019839a281406689048007007400180bb003204242af855900ae02e40118e4501ba1a741ab80b50272148414c81590041008e00c80bb066e003c05c805d003a156413386850abe06340018033072e00942f9845307a6009c04e80410872043401180f104f9009e17f8d451bb1009608a8198804302b408c401d87ce0062001c0190176007434280770006066c56681bd1545000e0cd80bb0032))) (q (ReplayFast.packedGroup 4 0x37440f380a90126077c277801701220e2c16a803300aa17140408e28800b000c084800700160044743811b063e004c006800f179a2f1c0028273040a2742007c01100ca15bc01881090006046c18f800b1d0e004c007819d003e0b5a007c001001a0424001802516322c441c2819d01ea008416b8401001d004e000806500de00d4166853301a209040f381a11291004600580070006046c08484f10082004418f8013000a036c10e8d0f179a01e401a85a1047d002e0038109008e357c00d82030212011c16b800302360c7c0ce800105fa014c5af40078006046c003800102120b5c0ce831f000602d4005801d0462016c00c400b8006014a003c00302360424023831f0016036c00a8007003a007c2788041000a00d4687813d126d007e0018e870602021c2998da500850076084800b01b6000418f80030026079c6c9819903fe28b200ac0b50212011c00580030236036c00084c9063e00341bc80ff043a018c036801303ce2acc06f838b033228b42a6802f006d001e08480470016000c08d80db00020c7c5e68b19000a015c003400b926228dc0348a32801302d4001811b0046002400582cb003a000c08d8109099200541c68e4500250056001811b003a002c084800d0596005402d8012803b0b2c0ba800b004e0074001800d0072) (q (ReplayFast.packedGroup 1 0x4002803f0b4229a44e680db04e6030460e824716dd0016003801100ca0004001811b063e003401883af02123a1c2b7800b0026001410e810d016a) (ReplayFast.packedGroup 0 0x2400380030236002c0088e87001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21619 : (runProg 6 (evenMask 217) (s21619,get4 s21619 0) p21619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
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
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  intro h12 h64 h72 h76 h78 h80 h84 h103 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u115 := (R u124 (R u116 (R u84 Z2663 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2669 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2672 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2674 84) 116) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s21619 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1238 84),(R (R Z5689 u106 106) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2230,Z7178,Z2230,Z2230⟩,Z3540⟩,⟨⟨Z300,(R Z4850 u72 72),Z300,Z300⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5842 u106 106),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7381,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3764⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5296 u106 106),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u80 Z1640 80),Z6576,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u103 Z2829 103),Z7738,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4230⟩,⟨⟨(R u93 Z1076 93),Z5537,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1974,Z6845,Z1974,Z1974⟩,(R Z3205 u128 128),(R Z4516 u100 100)⟩⟩,⟨⟨⟨Z35,(R Z4720 u120 120),Z35,Z35⟩,⟨Z1321,(R Z5716 u100 100),Z1321,Z1321⟩,⟨Z2253,Z7244,Z2253,Z2253⟩,Z3582⟩,⟨⟨Z365,(R (R (R Z4885 u72 72) u106 106) u120 120),Z365,Z365⟩,⟨(R u93 Z1490 93),(R Z5871 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2494 49),Z7543,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3866⟩,⟨⟨(R Z748 u16 16),Z5438,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6740,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2942,Z7777,Z2942,Z2942⟩,Z4350⟩,⟨⟨Z1131,(R Z5571 u106 106),Z1131,Z1131⟩,⟨(R u103 Z2023 103),Z6867,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u64 Z3273 64),Z4550⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4807 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1359,(R Z5743 u120 120),Z1359,Z1359⟩,⟨(R u45 Z2312 45),Z7324,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3644⟩,⟨⟨(R u12 Z475 12),Z5221,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1530 93),Z6187,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2588 49),Z7644,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4007 u72 72)⟩,⟨⟨Z883,Z5476,Z883,Z883⟩,⟨Z1825,Z6770,Z1825,Z1825⟩,(R Z3024 u60 60),(R Z4407 u120 120)⟩,⟨⟨Z1167,Z5606,Z1167,Z1167⟩,⟨Z2049,Z6979,Z2049,Z2049⟩,Z3357,Z4599⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4829 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1407,(R Z5788 u100 100),Z1407,Z1407⟩,⟨(R u109 Z2357 109),Z7353,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3712⟩,⟨⟨(R Z560 u76 76),Z5259,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1568 29),Z6452,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2752,Z7689,Z2752,Z2752⟩,(R Z4043 u72 72)⟩,⟨⟨(R Z988 u115 115),Z5510,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨Z1936,Z6824,Z1936,Z1936⟩,(R u124 (R u116 Z3093 116) 124),Z4468⟩,⟨⟨Z1200,Z5652,Z1200,Z1200⟩,⟨Z2160,Z7107,Z2160,Z2160⟩,Z3467,(R (R Z4660 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4696 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1260 29),(R Z5698 u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2237,Z7185,Z2237,Z2237⟩,Z3563⟩,⟨⟨(R u103 Z342 103),(R (R Z4855 u72 72) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5848 u106 106) u120 120),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7503,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3809⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5302,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6713,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u64 Z2848 64),Z7744,(R u64 Z2848 64),(R u64 Z2848 64)⟩,Z4234⟩,⟨⟨Z1091,(R Z5546 u100 100),Z1091,Z1091⟩,⟨(R u103 Z2007 103),Z6851,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u64 Z3216 64),Z4530⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4772 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1328,(R Z5721 u120 120),Z1328,Z1328⟩,⟨(R u124 Z2274 124),Z7257,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3595⟩,⟨⟨(R Z374 u16 16),(R (R Z4890 u72 72) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1497 93),Z5988,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),Z7568,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3875⟩,⟨⟨(R u80 Z758 80),(R Z5450 u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1765,Z6748,Z1765,Z1765⟩,⟨(R Z2967 u60 60),Z7798,(R Z2967 u60 60),(R Z2967 u60 60)⟩,Z4362⟩,⟨⟨Z1142,Z5576,Z1142,Z1142⟩,⟨(R u103 Z2027 103),Z6905,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u64 Z3280 64),(R (R Z4562 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4812 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1369,(R Z5749 u120 120),Z1369,Z1369⟩,⟨(R u109 Z2318 109),Z7334,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3652⟩,⟨⟨Z512,Z5236,Z512,Z512⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6251,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2681,Z7649,Z2681,Z2681⟩,(R Z4014 u72 72)⟩,⟨⟨(R u84 Z921 84),(R (R Z5490 u106 106) u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1833,Z6775,Z1833,Z1833⟩,(R u124 Z3031 124),Z4426⟩,⟨⟨Z1173,(R Z5621 u120 120),Z1173,Z1173⟩,⟨Z2083,Z6987,Z2083,Z2083⟩,Z3394,(R Z4607 u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4834 u72 72) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1411,(R Z5801 u106 106),Z1411,Z1411⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7358,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3722⟩,⟨⟨Z564,Z5266,Z564,Z564⟩,⟨(R u93 Z1582 93),Z6476,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2780,Z7697,Z2780,Z2780⟩,Z4200⟩,⟨⟨(R u116 (R u84 Z1024 84) 116),Z5519,(R u116 (R u84 Z1024 84) 116),(R u116 (R u84 Z1024 84) 116)⟩,⟨Z1943,Z6829,Z1943,Z1943⟩,(R u45 (R u29 Z3115 29) 45),(R Z4475 u100 100)⟩,⟨⟨Z1205,Z5657,Z1205,Z1205⟩,⟨Z2198,Z7123,Z2198,Z2198⟩,Z3495,(R Z4670 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4706,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1287 93),(R Z5704 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2241,Z7227,Z2241,Z2241⟩,Z3569⟩,⟨⟨(R u103 Z346 103),(R (R Z4863 u72 72) u100 100),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1476 29),Z5855,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2468 80),Z7509,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3830⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z5308 u120 120),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6720,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2863 u52 52),Z7750,(R Z2863 u52 52),(R Z2863 u52 52)⟩,(R Z4239 u120 120)⟩,⟨⟨Z1107,Z5553,Z1107,Z1107⟩,⟨(R u103 Z2011 103),Z6856,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R Z3259 u128 128),Z4535⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4779 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1343,(R Z5733 u106 106),Z1343,Z1343⟩,⟨(R u45 Z2301 45),Z7274,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3615⟩,⟨⟨(R u65 Z434 65),(R Z4896 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1502 29),Z6001,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2520 113),Z7616,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3885⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z5457 u106 106),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1789,Z6757,Z1789,Z1789⟩,(R u124 Z2985 124),(R Z4382 u100 100)⟩,⟨⟨Z1146,(R Z5582 u120 120),Z1146,Z1146⟩,⟨Z2041,Z6947,Z2041,Z2041⟩,Z3325,(R (R Z4574 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4819 u72 72) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1381,(R (R (R Z5770 u100 100) u106 106) u120 120),Z1381,Z1381⟩,⟨(R u109 Z2325 109),Z7340,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3672⟩,⟨⟨(R u12 Z520 12),Z5246,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1554 29),Z6353,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2713 113),Z7655,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4028 u72 72)⟩,⟨⟨Z953,Z5497,Z953,Z953⟩,⟨(R Z1844 u52 52),Z6798,(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3044,(R Z4442 u106 106)⟩,⟨⟨Z1184,(R Z5637 u106 106),Z1184,Z1184⟩,⟨(R u109 Z2128 109),Z7002,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3433,Z4619⟩⟩,⟨⟨⟨Z250,(R Z4840 u72 72),Z250,Z250⟩,⟨(R u12 Z1419 12),(R Z5807 u120 120),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2385 45),Z7363,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3737⟩,⟨⟨(R u12 Z573 12),(R Z5276 u100 100),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1592 93),Z6500,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2786 u114 114) u120 120),Z7707,(R (R Z2786 u114 114) u120 120),(R (R Z2786 u114 114) u120 120)⟩,Z4210⟩,⟨⟨(R u116 (R u84 Z1031 84) 116),Z5527,(R u116 (R u84 Z1031 84) 116),(R u116 (R u84 Z1031 84) 116)⟩,⟨Z1956,Z6834,Z1956,Z1956⟩,(R u109 (R u93 Z3147 93) 109),(R Z4499 u120 120)⟩,⟨⟨Z1215,(R Z5667 u100 100),Z1215,Z1215⟩,⟨Z2212,Z7129,Z2212,Z2212⟩,Z3505,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4715 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1307,(R Z5711 u100 100),Z1307,Z1307⟩,⟨(R u12 Z2246 12),Z7233,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3575⟩,⟨⟨Z357,(R (R Z4872 u72 72) u120 120),Z357,Z357⟩,⟨(R u93 Z1485 93),Z5862,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2479 80),Z7531,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3855⟩,⟨⟨Z724,Z5426,Z724,Z724⟩,⟨Z1712,Z6724,Z1712,Z1712⟩,⟨(R u113 Z2928 113),Z7771,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4248⟩,⟨⟨Z1116,Z5558,Z1116,Z1116⟩,⟨(R u103 Z2016 103),Z6861,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u64 Z3266 64),(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4799 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1354,Z5738,Z1354,Z1354⟩,⟨(R u45 Z2305 45),Z7309,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3619⟩,⟨⟨(R u65 Z447 65),(R Z4903 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1509 29),Z6103,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),Z7636,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3990 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5462,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1819,Z6765,Z1819,Z1819⟩,(R Z3020 u60 60),Z4400⟩,⟨⟨Z1151,(R Z5598 u100 100),Z1151,Z1151⟩,⟨Z2045,Z6973,Z2045,Z2045⟩,Z3339,(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4824 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1400,(R Z5781 u100 100),Z1400,Z1400⟩,⟨(R u45 Z2332 45),Z7346,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3679⟩,⟨⟨Z551,(R Z5254 u120 120),Z551,Z551⟩,⟨(R u29 Z1564 29),Z6412,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2734,Z7665,Z2734,Z2734⟩,(R (R Z4034 u72 72) u120 120)⟩,⟨⟨(R u84 Z967 84),Z5502,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6819,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u124 (R u116 Z3086 116) 124),(R Z4454 u120 120)⟩,⟨⟨Z1196,Z5645,Z1196,Z1196⟩,⟨Z2156,Z7057,Z2156,Z2156⟩,Z3462,(R Z4655 u106 106)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R Z4845 u72 72) u120 120),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1441 84),(R Z5813 u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2398 45),Z7375,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3758⟩,⟨⟨(R u12 Z580 12),Z5283,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1606,Z6541,Z1606,Z1606⟩,⟨Z2805,Z7733,Z2805,Z2805⟩,(R Z4216 u100 100)⟩,⟨⟨(R u84 Z1036 84),(R Z5532 u100 100),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1967,Z6840,Z1967,Z1967⟩,(R u64 Z3170 64),Z4508⟩,⟨⟨(R Z1226 u20 20),Z5674,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2220,Z7150,Z2220,Z2220⟩,Z3531,(R Z4680 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4693 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5691 u106 106),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2233,Z7180,Z2233,Z2233⟩,Z3542⟩,⟨⟨Z308,(R (R Z4852 u72 72) u106 106),Z308,Z308⟩,⟨(R u84 Z1450 84),(R (R Z5843 u106 106) u120 120),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2420 109),Z7493,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3767⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5297 u106 106),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u80 Z1646 80),Z6596,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u103 Z2833 103),Z7739,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z4231⟩,⟨⟨(R u93 Z1077 93),(R Z5538 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1975,Z6846,Z1975,Z1975⟩,(R Z3207 u128 128),Z4519⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4730,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1322,(R Z5718 u106 106),Z1322,Z1322⟩,⟨(R u12 Z2255 12),Z7249,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3589⟩,⟨⟨Z366,(R (R Z4887 u72 72) u106 106),Z366,Z366⟩,⟨(R u93 Z1492 93),Z5968,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2496 49),Z7544,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3868⟩,⟨⟨(R u80 Z755 80),(R Z5439 u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6741,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2946,Z7778,Z2946,Z2946⟩,Z4352⟩,⟨⟨Z1134,Z5572,Z1134,Z1134⟩,⟨(R u103 Z2024 103),Z6874,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u64 Z3274 64),Z4551⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4808 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1360,Z5745,Z1360,Z1360⟩,⟨(R u109 Z2313 109),Z7325,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3647⟩,⟨⟨(R u78 Z491 78),Z5230,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1531 93),Z6189,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2589 49),Z7645,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R Z4010 u72 72) u100 100)⟩,⟨⟨(R Z906 u20 20),(R Z5477 u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1827,Z6771,Z1827,Z1827⟩,(R u124 Z3026 124),(R Z4408 u120 120)⟩,⟨⟨Z1169,Z5607,Z1169,Z1169⟩,⟨Z2050,Z6982,Z2050,Z2050⟩,Z3359,Z4600⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4831 u72 72) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1408,(R Z5796 u106 106),Z1408,Z1408⟩,⟨(R u109 Z2358 109),Z7354,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3716⟩,⟨⟨(R Z561 u76 76),(R Z5261 u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1569 29),Z6456,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2754,Z7690,Z2754,Z2754⟩,(R Z4046 u72 72)⟩,⟨⟨(R u84 Z1016 84),Z5512,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1937,Z6825,Z1937,Z1937⟩,(R u124 Z3094 124),Z4470⟩,⟨⟨Z1201,(R Z5653 u100 100),Z1201,Z1201⟩,⟨Z2162,Z7108,Z2162,Z2162⟩,Z3488,(R Z4666 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4702,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1261 29),Z5700,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2238,Z7203,Z2238,Z2238⟩,Z3564⟩,⟨⟨Z343,(R Z4857 u72 72),Z343,Z343⟩,⟨(R u29 Z1469 29),(R (R Z5849 u106 106) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2424 109),Z7504,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3823⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5303 u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6715,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u64 Z2849 64),Z7745,(R u64 Z2849 64),(R u64 Z2849 64)⟩,Z4235⟩,⟨⟨Z1095,(R (R Z5547 u100 100) u120 120),Z1095,Z1095⟩,⟨(R u103 Z2008 103),Z6852,(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z3237,Z4531⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4773 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1330,Z5723,Z1330,Z1330⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z7258,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,Z3596⟩,⟨⟨(R Z377 u16 16),(R Z4892 u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5992,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2517 113),Z7571,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3877⟩,⟨⟨(R Z776 u77 77),Z5452,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1773,Z6752,Z1773,Z1773⟩,⟨(R Z2968 u60 60),Z7801,(R Z2968 u60 60),(R Z2968 u60 60)⟩,Z4376⟩,⟨⟨Z1143,(R Z5577 u120 120),Z1143,Z1143⟩,⟨(R u103 Z2028 103),Z6922,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u64 Z3284 64),(R (R Z4563 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4815 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1374,Z5752,Z1374,Z1374⟩,⟨(R u109 Z2319 109),Z7335,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3654⟩,⟨⟨(R u12 Z516 12),Z5242,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1535 93),Z6263,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2682 49),Z7650,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4015 u72 72)⟩,⟨⟨(R u84 Z923 84),(R Z5493 u106 106),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1836,Z6777,Z1836,Z1836⟩,(R u124 Z3032 124),(R Z4430 u100 100)⟩,⟨⟨Z1175,Z5623,Z1175,Z1175⟩,⟨(R u45 Z2084 45),Z6992,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3395,(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4836 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1413,Z5802,Z1413,Z1413⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7359,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3724⟩,⟨⟨(R u12 Z567 12),Z5267,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1583 93),Z6477,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2781 u114 114) u120 120),Z7698,(R (R Z2781 u114 114) u120 120),(R (R Z2781 u114 114) u120 120)⟩,Z4202⟩,⟨⟨(R u116 (R u84 Z1025 84) 116),Z5520,(R u116 (R u84 Z1025 84) 116),(R u116 (R u84 Z1025 84) 116)⟩,⟨Z1945,Z6830,Z1945,Z1945⟩,(R u45 (R u29 Z3121 29) 45),Z4494⟩,⟨⟨Z1209,Z5658,Z1209,Z1209⟩,⟨Z2199,Z7124,Z2199,Z2199⟩,Z3498,(R Z4671 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1292 93),Z5707,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2242,Z7228,Z2242,Z2242⟩,Z3570⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4864 u72 72) u100 100) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1477 29),Z5856,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2470 80),Z7514,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3843⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z5309 u120 120),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6721,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2895 49),Z7752,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4240 u120 120)⟩,⟨⟨Z1108,Z5554,Z1108,Z1108⟩,⟨(R u103 Z2012 103),Z6858,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R Z3260 u128 128),Z4536⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4780 u72 72) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1349,(R (R Z5734 u106 106) u120 120),Z1349,Z1349⟩,⟨(R u45 Z2302 45),Z7275,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3616⟩,⟨⟨(R u65 Z440 65),(R Z4897 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1504 29),Z6004,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z7633,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3886⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5458,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1791 u39 39),Z6759,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R (R Z2997 u106 106) u114 114),(R Z4383 u100 100)⟩,⟨⟨Z1147,(R Z5583 u120 120),Z1147,Z1147⟩,⟨Z2042,Z6951,Z2042,Z2042⟩,Z3327,(R (R Z4575 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4820 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1382,(R (R Z5773 u100 100) u106 106),Z1382,Z1382⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7343,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3674⟩,⟨⟨(R u12 Z522 12),Z5247,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1555 29),Z6355,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2714 113),Z7657,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4030 u72 72)⟩,⟨⟨Z954,Z5498,Z954,Z954⟩,⟨Z1871,Z6799,Z1871,Z1871⟩,(R Z3051 u115 115),Z4446⟩,⟨⟨Z1191,(R Z5639 u120 120),Z1191,Z1191⟩,⟨(R Z2133 u106 106),Z7020,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3434,Z4620⟩⟩,⟨⟨⟨Z259,(R (R Z4842 u72 72) u106 106),Z259,Z259⟩,⟨(R u12 Z1425 12),Z5809,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2386 45),Z7368,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3738⟩,⟨⟨(R u12 Z574 12),Z5279,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1593 93),Z6517,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2787,Z7708,Z2787,Z2787⟩,Z4211⟩,⟨⟨(R u116 (R u84 Z1033 84) 116),(R Z5528 u120 120),(R u116 (R u84 Z1033 84) 116),(R u116 (R u84 Z1033 84) 116)⟩,⟨Z1962,Z6835,Z1962,Z1962⟩,(R u109 (R u93 Z3150 93) 109),(R Z4500 u120 120)⟩,⟨⟨Z1216,(R (R Z5668 u100 100) u120 120),Z1216,Z1216⟩,⟨Z2217,Z7130,Z2217,Z2217⟩,Z3506,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4716 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1309,(R Z5712 u100 100),Z1309,Z1309⟩,⟨Z2247,Z7240,Z2247,Z2247⟩,Z3578⟩,⟨⟨Z359,(R Z4874 u72 72),Z359,Z359⟩,⟨(R u93 Z1486 93),(R Z5864 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u128 128),Z7539,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3856⟩,⟨⟨(R Z745 u16 16),(R Z5427 u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1723,Z6726,Z1723,Z1723⟩,⟨(R u113 Z2933 113),Z7772,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4250⟩,⟨⟨Z1117,(R Z5567 u106 106),Z1117,Z1117⟩,⟨(R u103 Z2019 103),Z6864,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u64 Z3267 64),Z4546⟩⟩,⟨⟨⟨Z88,(R Z4802 u72 72),Z88,Z88⟩,⟨Z1355,(R Z5739 u120 120),Z1355,Z1355⟩,⟨(R u45 Z2306 45),Z7312,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3620⟩,⟨⟨(R u65 Z452 65),Z5217,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1527 93),Z6128,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),Z7638,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3998 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5463,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1820,Z6767,Z1820,Z1820⟩,(R Z3021 u60 60),Z4402⟩,⟨⟨Z1154,Z5602,Z1154,Z1154⟩,⟨Z2046,Z6974,Z2046,Z2046⟩,Z3341,(R Z4587 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4825 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1402,(R Z5782 u100 100),Z1402,Z1402⟩,⟨(R u45 Z2334 45),Z7348,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3707⟩,⟨⟨Z555,Z5256,Z555,Z555⟩,⟨(R u29 Z1565 29),Z6416,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2748,Z7671,Z2748,Z2748⟩,(R (R Z4035 u72 72) u120 120)⟩,⟨⟨(R u84 Z968 84),(R Z5504 u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1924,Z6820,Z1924,Z1924⟩,(R u124 (R u116 Z3087 116) 124),(R Z4455 u120 120)⟩,⟨⟨Z1197,Z5646,Z1197,Z1197⟩,⟨Z2157,Z7061,Z2157,Z2157⟩,Z3463,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z4847 u72 72),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u124 Z1443 124),Z5816,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2409 109),Z7378,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3759⟩,⟨⟨(R u12 Z581 12),Z5284,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u64 Z1624 64),Z6544,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2810 u39 39),Z7734,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z4219⟩,⟨⟨Z1042,Z5533,Z1042,Z1042⟩,⟨Z1969,Z6841,Z1969,Z1969⟩,Z3183,Z4512⟩,⟨⟨(R u84 Z1228 84),Z5675,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2223,Z7156,Z2223,Z2223⟩,Z3533,Z4686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4694 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1254,(R Z5694 u120 120),Z1254,Z1254⟩,⟨Z2235,Z7181,Z2235,Z2235⟩,Z3543⟩,⟨⟨Z340,(R Z4853 u72 72),Z340,Z340⟩,⟨(R u124 Z1452 124),(R Z5845 u106 106),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2421 109),Z7501,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3773⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5299 u120 120),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u80 Z1649 80),Z6612,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2835 u115 115) u120 120),Z7741,(R (R Z2835 u115 115) u120 120),(R (R Z2835 u115 115) u120 120)⟩,Z4232⟩,⟨⟨(R u93 Z1082 93),Z5540,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2004 103),Z6848,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R Z3208 u128 128),(R Z4526 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4731,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1323,Z5719,Z1323,Z1323⟩,⟨(R u12 Z2257 12),Z7250,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3591⟩,⟨⟨Z369,(R (R Z4888 u72 72) u106 106),Z369,Z369⟩,⟨(R u93 Z1493 93),Z5980,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),Z7550,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3873⟩,⟨⟨(R u80 Z756 80),Z5441,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z6743,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2952,Z7780,Z2952,Z2952⟩,(R Z4354 u120 120)⟩,⟨⟨Z1137,(R Z5573 u120 120),Z1137,Z1137⟩,⟨(R u103 Z2025 103),Z6889,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u64 Z3278 64),Z4552⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4809 u72 72) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1362,Z5746,Z1362,Z1362⟩,⟨(R u109 Z2314 109),Z7332,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3649⟩,⟨⟨(R u78 Z502 78),(R Z5231 u120 120),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6241,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2590 49),Z7647,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z4011 u72 72) u100 100)⟩,⟨⟨(R Z907 u20 20),Z5480,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1829,Z6772,Z1829,Z1829⟩,(R u124 Z3028 124),Z4414⟩,⟨⟨Z1170,(R (R Z5613 u100 100) u120 120),Z1170,Z1170⟩,⟨(R u103 Z2058 103),Z6984,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3392,Z4603⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4832 u72 72),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1409,(R (R Z5798 u106 106) u120 120),Z1409,Z1409⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7355,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3718⟩,⟨⟨(R Z562 u76 76),Z5262,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1580 93),Z6460,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2768,Z7692,Z2768,Z2768⟩,(R Z4047 u72 72)⟩,⟨⟨(R u116 (R u84 Z1019 84) 116),Z5516,(R u116 (R u84 Z1019 84) 116),(R u116 (R u84 Z1019 84) 116)⟩,⟨Z1940,Z6826,Z1940,Z1940⟩,(R u124 (R u116 Z3098 116) 124),Z4472⟩,⟨⟨Z1203,Z5654,Z1203,Z1203⟩,⟨Z2189,Z7110,Z2189,Z2189⟩,Z3489,(R Z4667 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4703,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1281 93),Z5701,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2239,Z7207,Z2239,Z2239⟩,Z3566⟩,⟨⟨(R u103 Z344 103),(R Z4858 u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1470 29),(R Z5852 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2435,Z7505,Z2435,Z2435⟩,Z3825⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z5305,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6717,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u64 Z2855 64),Z7746,(R u64 Z2855 64),(R u64 Z2855 64)⟩,Z4236⟩,⟨⟨Z1102,(R Z5549 u100 100),Z1102,Z1102⟩,⟨(R u103 Z2009 103),Z6853,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3255,Z4532⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4775 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1337,Z5724,Z1337,Z1337⟩,⟨(R u45 Z2297 45),Z7263,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3613⟩,⟨⟨(R Z378 u16 16),(R Z4893 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1500,Z5996,Z1500,Z1500⟩,⟨(R u113 Z2518 113),Z7573,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3881⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z5454 u100 100),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R Z1786 u39 39),Z6753,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u124 Z2973 124),Z7828,(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4378⟩,⟨⟨Z1144,Z5579,Z1144,Z1144⟩,⟨(R u103 Z2029 103),Z6924,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3319,(R (R Z4564 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4816 u72 72) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1375,(R (R Z5757 u100 100) u120 120),Z1375,Z1375⟩,⟨(R u109 Z2322 109),Z7336,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3656⟩,⟨⟨(R u12 Z518 12),(R Z5243 u120 120),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6264,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2705,Z7652,Z2705,Z2705⟩,(R (R Z4022 u72 72) u106 106)⟩,⟨⟨(R Z934 u114 114),Z5494,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1840,Z6794,Z1840,Z1840⟩,(R u124 Z3035 124),(R Z4431 u100 100)⟩,⟨⟨Z1177,Z5624,Z1177,Z1177⟩,⟨(R u109 Z2121 109),Z6994,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3399,Z4615⟩⟩,⟨⟨⟨(R Z244 u77 77),(R Z4837 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1414,(R Z5803 u120 120),Z1414,Z1414⟩,⟨Z2382,Z7360,Z2382,Z2382⟩,Z3733⟩,⟨⟨(R u12 Z568 12),(R (R Z5273 u100 100) u120 120),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1590 93),Z6485,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2782 u114 114) u120 120),Z7703,(R (R Z2782 u114 114) u120 120),(R (R Z2782 u114 114) u120 120)⟩,Z4206⟩,⟨⟨(R u116 (R u84 Z1028 84) 116),Z5521,(R u116 (R u84 Z1028 84) 116),(R u116 (R u84 Z1028 84) 116)⟩,⟨Z1948,Z6831,Z1948,Z1948⟩,(R u45 (R u29 Z3125 29) 45),Z4496⟩,⟨⟨Z1210,(R Z5659 u120 120),Z1210,Z1210⟩,⟨Z2209,Z7125,Z2209,Z2209⟩,Z3500,(R Z4672 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1293 93),(R Z5708 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2243,Z7229,Z2243,Z2243⟩,Z3572⟩,⟨⟨Z354,(R (R Z4866 u72 72) u100 100),Z354,Z354⟩,⟨(R u29 Z1483 29),(R Z5858 u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2474 80),Z7515,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3847⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z5312,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6722,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2921 113),Z7764,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4246⟩,⟨⟨Z1111,(R Z5555 u120 120),Z1111,Z1111⟩,⟨(R u103 Z2013 103),Z6859,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z3261 u128 128),(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4782 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1350,(R Z5736 u106 106),Z1350,Z1350⟩,⟨(R u45 Z2303 45),Z7290,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3617⟩,⟨⟨(R u65 Z441 65),(R (R Z4899 u72 72) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1505 29),Z6012,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2527 49),Z7634,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3982 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5459,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1809 103),Z6760,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2999,(R Z4384 u100 100)⟩,⟨⟨Z1148,Z5586,Z1148,Z1148⟩,⟨Z2043,Z6956,Z2043,Z2043⟩,Z3333,(R (R Z4576 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4821 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1383,(R (R Z5775 u100 100) u120 120),Z1383,Z1383⟩,⟨(R u45 Z2330 45),Z7344,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3675⟩,⟨⟨Z531,Z5249,Z531,Z531⟩,⟨(R u29 Z1556 29),Z6372,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2720 113),Z7658,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4031 u72 72)⟩,⟨⟨(R Z959 u20 20),(R Z5499 u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6806,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u124 (R u116 Z3080 116) 124),Z4450⟩,⟨⟨Z1193,Z5642,Z1193,Z1193⟩,⟨Z2150,Z7041,Z2150,Z2150⟩,Z3437,(R Z4651 u106 106)⟩⟩,⟨⟨⟨Z263,(R Z4843 u72 72),Z263,Z263⟩,⟨(R (R Z1435 u20 20) u60 60),Z5810,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2394 45),Z7370,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3741⟩,⟨⟨(R u12 Z575 12),Z5280,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1594 93),Z6520,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2796,Z7714,Z2796,Z2796⟩,Z4212⟩,⟨⟨(R u116 (R u84 Z1034 84) 116),Z5530,(R u116 (R u84 Z1034 84) 116),(R u116 (R u84 Z1034 84) 116)⟩,⟨Z1963,Z6837,Z1963,Z1963⟩,(R u109 (R u93 Z3151 93) 109),Z4506⟩,⟨⟨Z1217,(R Z5670 u100 100),Z1217,Z1217⟩,⟨Z2218,Z7137,Z2218,Z2218⟩,Z3527,(R Z4678 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4718 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1311,(R (R Z5713 u100 100) u120 120),Z1311,Z1311⟩,⟨(R u12 Z2249 12),Z7241,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3579⟩,⟨⟨Z360,(R Z4875 u72 72),Z360,Z360⟩,⟨(R u93 Z1488 93),(R Z5865 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),Z7541,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3857⟩,⟨⟨(R Z746 u16 16),Z5430,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1736,Z6729,Z1736,Z1736⟩,⟨(R u113 Z2934 113),Z7773,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4251⟩,⟨⟨Z1119,(R (R Z5568 u106 106) u120 120),Z1119,Z1119⟩,⟨(R u103 Z2021 103),Z6865,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u64 Z3268 64),Z4547⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4804 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1356,Z5741,Z1356,Z1356⟩,⟨(R u45 Z2308 45),Z7313,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3639⟩,⟨⟨(R Z455 u77 77),(R Z5218 u120 120),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1528 93),Z6171,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2532 49),Z7639,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z4004 u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5469 u100 100) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,Z6768,Z1822,Z1822⟩,(R Z3022 u60 60),Z4404⟩,⟨⟨Z1155,Z5603,Z1155,Z1155⟩,⟨Z2047,Z6975,Z2047,Z2047⟩,Z3351,(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4826 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1403,(R (R Z5784 u100 100) u120 120),Z1403,Z1403⟩,⟨(R u45 Z2335 45),Z7350,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3708⟩,⟨⟨Z557,Z5257,Z557,Z557⟩,⟨(R u29 Z1566 29),Z6449,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2749,Z7679,Z2749,Z2749⟩,(R (R Z4036 u72 72) u120 120)⟩,⟨⟨(R u84 Z970 84),(R Z5505 u120 120),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1925,Z6821,Z1925,Z1925⟩,(R u124 Z3088 124),(R Z4456 u120 120)⟩,⟨⟨Z1198,(R Z5648 u120 120),Z1198,Z1198⟩,⟨Z2158,Z7066,Z2158,Z2158⟩,Z3464,(R (R Z4658 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z4848 u72 72),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1444 84),(R (R Z5839 u106 106) u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7379,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3761⟩,⟨⟨(R u12 Z585 12),(R Z5293 u106 106),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1627 u16 16),Z6564,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u103 Z2827 103),Z7736,(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z4226 u106 106)⟩,⟨⟨(R u29 Z1044 29),(R Z5535 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1971,Z6843,Z1971,Z1971⟩,Z3201,(R Z4514 u100 100)⟩,⟨⟨Z1229,(R Z5676 u120 120),Z1229,Z1229⟩,⟨Z2224,Z7176,Z2224,Z2224⟩,Z3536,Z4687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4695 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1255 29),Z5696,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2236,Z7183,Z2236,Z2236⟩,Z3550⟩,⟨⟨(R u103 Z341 103),(R Z4854 u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5846 u106 106),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7502,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3774⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5301,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R Z1654 u128 128),Z6648,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u64 Z2842 64),Z7743,(R u64 Z2842 64),(R u64 Z2842 64)⟩,Z4233⟩,⟨⟨(R u93 Z1083 93),Z5541,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2006 103),Z6849,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z3211,(R Z4527 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4732,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1327,Z5720,Z1327,Z1327⟩,⟨(R u12 Z2260 12),Z7255,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3594⟩,⟨⟨Z372,(R Z4889 u72 72),Z372,Z372⟩,⟨(R u93 Z1495 93),Z5984,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z7567,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3874⟩,⟨⟨(R u80 Z757 80),Z5449,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1763 u106 106) u114 114),Z6746,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2965,Z7792,Z2965,Z2965⟩,(R Z4356 u120 120)⟩,⟨⟨Z1140,Z5575,Z1140,Z1140⟩,⟨(R u103 Z2026 103),Z6893,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u64 Z3279 64),(R Z4554 u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4811 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1368,(R Z5748 u120 120),Z1368,Z1368⟩,⟨(R u109 Z2315 109),Z7333,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3651⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5233,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1533 93),Z6249,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2591 49),Z7648,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R u84 Z920 84),(R Z5489 u106 106),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1831,Z6774,Z1831,Z1831⟩,(R u124 Z3029 124),Z4415⟩,⟨⟨Z1172,(R Z5616 u100 100),Z1172,Z1172⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z6985,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,Z3393,Z4604⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4833 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1410,(R Z5800 u106 106),Z1410,Z1410⟩,⟨(R u109 Z2363 109),Z7357,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3719⟩,⟨⟨(R Z563 u76 76),(R Z5264 u120 120),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1581 93),Z6473,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2769,Z7695,Z2769,Z2769⟩,Z4199⟩,⟨⟨(R u116 (R u84 Z1022 84) 116),(R Z5517 u120 120),(R u116 (R u84 Z1022 84) 116),(R u116 (R u84 Z1022 84) 116)⟩,⟨Z1942,Z6827,Z1942,Z1942⟩,(R (R u124 Z3101 124) u128 128),(R Z4474 u100 100)⟩,⟨⟨Z1204,(R Z5656 u106 106),Z1204,Z1204⟩,⟨Z2197,Z7111,Z2197,Z2197⟩,Z3493,(R Z4668 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4704,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1286 93),(R Z5703 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2240,Z7224,Z2240,Z2240⟩,Z3568⟩,⟨⟨(R u103 Z345 103),(R (R Z4859 u72 72) u100 100),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1473 29),(R Z5853 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2457 u16 16),Z7507,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3829⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z5306,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6719,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u64 Z2860 64),Z7749,(R u64 Z2860 64),(R u64 Z2860 64)⟩,(R Z4238 u120 120)⟩,⟨⟨Z1105,(R Z5550 u100 100),Z1105,Z1105⟩,⟨(R u103 Z2010 103),Z6854,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R Z3258 u128 128),Z4534⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4778 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1342,(R Z5732 u106 106),Z1342,Z1342⟩,⟨(R u45 Z2298 45),Z7265,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3614⟩,⟨⟨(R Z379 u16 16),(R (R Z4894 u72 72) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1501 29),Z6000,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),Z7590,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3882⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5455,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R Z1788 u39 39),Z6756,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u124 Z2976 124),Z4379⟩,⟨⟨Z1145,Z5580,Z1145,Z1145⟩,⟨Z2030,Z6925,Z2030,Z2030⟩,Z3320,(R Z4567 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4817 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1380,(R Z5760 u100 100),Z1380,Z1380⟩,⟨(R u109 Z2323 109),Z7338,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3660⟩,⟨⟨(R u12 Z519 12),Z5245,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1553,Z6267,Z1553,Z1553⟩,⟨(R u113 Z2708 113),Z7653,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4027 u72 72)⟩,⟨⟨Z936,(R Z5495 u120 120),Z936,Z936⟩,⟨(R Z1842 u52 52),Z6795,(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z3038,Z4434⟩,⟨⟨Z1178,(R (R Z5634 u106 106) u120 120),Z1178,Z1178⟩,⟨(R u109 Z2122 109),Z6999,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3432,Z4616⟩⟩,⟨⟨⟨Z247,(R Z4838 u72 72),Z247,Z247⟩,⟨(R u12 Z1416 12),Z5806,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2383 45),Z7362,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3735⟩,⟨⟨(R u12 Z569 12),(R Z5275 u100 100),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1591 93),Z6496,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2783 u114 114) u120 120),Z7705,(R (R Z2783 u114 114) u120 120),(R (R Z2783 u114 114) u120 120)⟩,Z4207⟩,⟨⟨(R u116 (R u84 Z1030 84) 116),Z5526,(R u116 (R u84 Z1030 84) 116),(R u116 (R u84 Z1030 84) 116)⟩,⟨Z1953,Z6832,Z1953,Z1953⟩,(R u109 (R u93 Z3141 93) 109),(R Z4498 u120 120)⟩,⟨⟨Z1211,Z5661,Z1211,Z1211⟩,⟨Z2211,Z7126,Z2211,Z2211⟩,Z3503,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4714 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1304,(R (R Z5710 u100 100) u106 106),Z1304,Z1304⟩,⟨Z2244,Z7231,Z2244,Z2244⟩,Z3574⟩,⟨⟨Z356,(R (R Z4867 u72 72) u100 100),Z356,Z356⟩,⟨(R u93 Z1484 93),(R Z5859 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2476 80),Z7523,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3852⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5420,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6723,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2927 113),Z7769,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4247⟩,⟨⟨Z1114,Z5557,Z1114,Z1114⟩,⟨(R u103 Z2015 103),Z6860,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z3263,(R Z4539 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4783 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1353,(R Z5737 u106 106),Z1353,Z1353⟩,⟨(R u45 Z2304 45),Z7308,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3618⟩,⟨⟨(R u65 Z446 65),(R (R Z4900 u72 72) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1507 29),Z6024,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),Z7635,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3983 u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5460 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6762,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,Z3018,(R Z4394 u106 106)⟩,⟨⟨Z1149,(R Z5594 u120 120),Z1149,Z1149⟩,⟨Z2044,Z6971,Z2044,Z2044⟩,Z3335,(R Z4583 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4822 u72 72) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1395,(R Z5778 u100 100),Z1395,Z1395⟩,⟨(R u45 Z2331 45),Z7345,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3677⟩,⟨⟨Z550,Z5253,Z550,Z550⟩,⟨(R u29 Z1557 29),Z6408,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2731,Z7660,Z2731,Z2731⟩,(R Z4032 u72 72)⟩,⟨⟨(R Z960 u20 20),Z5501,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6818,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u124 Z3082 124),Z4452⟩,⟨⟨Z1195,(R Z5643 u120 120),Z1195,Z1195⟩,⟨Z2152,Z7055,Z2152,Z2152⟩,Z3460,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u78 Z281 78),(R Z4844 u72 72),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1440,(R Z5812 u120 120),Z1440,Z1440⟩,⟨(R u45 Z2395 45),Z7372,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3756⟩,⟨⟨(R u12 Z579 12),(R Z5281 u120 120),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1595 93),Z6536,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2802,Z7715,Z2802,Z2802⟩,(R Z4215 u100 100)⟩,⟨⟨(R u116 (R u84 Z1035 84) 116),Z5531,(R u116 (R u84 Z1035 84) 116),(R u116 (R u84 Z1035 84) 116)⟩,⟨Z1966,Z6839,Z1966,Z1966⟩,(R u64 Z3169 64),Z4507⟩,⟨⟨Z1221,(R Z5671 u100 100),Z1221,Z1221⟩,⟨Z2219,Z7145,Z2219,Z2219⟩,Z3528,(R Z4679 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4719 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1316,(R Z5715 u100 100),Z1316,Z1316⟩,⟨(R u12 Z2251 12),Z7243,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3581⟩,⟨⟨Z363,(R (R Z4884 u72 72) u106 106),Z363,Z363⟩,⟨(R u93 Z1489 93),Z5868,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2492 49),Z7542,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3861⟩,⟨⟨(R Z747 u16 16),Z5434,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),Z6736,(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨(R u113 Z2939 113),Z7774,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4326⟩,⟨⟨Z1125,(R Z5570 u106 106),Z1125,Z1125⟩,⟨(R u103 Z2022 103),Z6866,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u64 Z3272 64),Z4548⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4806 u72 72) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1357,Z5742,Z1357,Z1357⟩,⟨(R u45 Z2310 45),Z7322,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3642⟩,⟨⟨Z459,Z5220,Z459,Z459⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6185,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2586 49),Z7643,(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z4006 u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5472 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1823,Z6769,Z1823,Z1823⟩,(R Z3023 u60 60),(R Z4406 u120 120)⟩,⟨⟨Z1160,(R Z5604 u120 120),Z1160,Z1160⟩,⟨Z2048,Z6977,Z2048,Z2048⟩,Z3352,(R Z4595 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4827 u72 72),Z141,Z141⟩,⟨Z1406,(R (R Z5785 u100 100) u120 120),Z1406,Z1406⟩,⟨(R u45 Z2337 45),Z7351,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3710⟩,⟨⟨(R Z559 u76 76),(R Z5258 u100 100),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1567 29),Z6451,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2750,Z7688,Z2750,Z2750⟩,(R Z4042 u72 72)⟩,⟨⟨Z979,Z5508,Z979,Z979⟩,⟨Z1931,Z6822,Z1931,Z1931⟩,(R u124 (R u116 Z3092 116) 124),Z4462⟩,⟨⟨Z1199,(R Z5649 u120 120),Z1199,Z1199⟩,⟨Z2159,Z7087,Z2159,Z2159⟩,Z3465,(R (R Z4659 u106 106) u120 120)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z4849 u72 72) u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u124 Z1446 124),(R Z5841 u106 106),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2411 109),Z7380,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3763⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z5294 u106 106) u120 120),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u80 Z1638 80),Z6573,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2828,Z7737,Z2828,Z2828⟩,(R Z4227 u106 106)⟩,⟨⟨(R u93 Z1070 93),Z5536,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1972,Z6844,Z1972,Z1972⟩,Z3202,(R Z4515 u100 100)⟩,⟨⟨(R u84 Z1232 84),Z5678,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2229,Z7177,Z2229,Z2229⟩,Z3538,Z4688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21619 ok21619)
