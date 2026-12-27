import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s15822 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896071250339426730030) (lf 57349) (lf 57349)) (lf 1062952877763674276) (lf 48934106488855) (lf 7047159865)) (node (node (lf 13624254603) (lf 8855446079352376918102) (lf 13624254603) (lf 13624254603)) (lf 135802102669479) (lf 6376054863) (lf 3359035)) (node (node (lf 118209782145159) (lf 7969822183543728963604) (lf 118209782145159) (lf 118209782145159)) (lf 16980091061) (lf 6912794663) (lf 3187075)) (node (node (lf 56628540203047) (lf 828752495148138532) (lf 56628540203047) (lf 56628540203047)) (lf 15638143113) (lf 62129856913457) (lf 1008922877850550356))) (node (node (node (lf 1335443) (lf 9298023803242437673012) (lf 1335443) (lf 1335443)) (lf 131403384938639) (lf 9076798002144061571222) (lf 135255903944894)) (node (node (lf 13758734477) (lf 7969660047360073564168) (lf 13758734477) (lf 13758734477)) (lf 35737953558569) (lf 123709958095064) (lf 3391821)) (node (node (lf 3825475593) (lf 8781388851895389683734) (lf 3825475593) (lf 3825475593)) (lf 12819292319) (lf 132506789388457) (lf 1008913529518686238)) (node (node (lf 1384489) (lf 8781478931584518651940) (lf 1384489) (lf 1384489)) (lf 59928551661581) (lf 16175169768) (lf 8264925058224903012382))) (node (node (node (lf 13221666949) (lf 9298167919530025418806) (lf 13221666949) (lf 13221666949)) (lf 3691421747) (lf 761939) (lf 3293449)) (node (node (lf 9530605704) (lf 7969732107153134878732) (lf 9530605704) (lf 9530605704)) (lf 864792845495992488) (lf 1925351) (lf 3424597)) (node (node (lf 18144022421519) (lf 891802890870751264) (lf 18144022421519) (lf 18144022421519)) (lf 680003) (lf 68726792233005) (lf 1008901980485607470)) (node (node (lf 57727112224777) (lf 8707836070477622345764) (lf 57727112224777) (lf 57727112224777)) (lf 100949364644899552838074382) (lf 139104664461493) (lf 8265105202209998159902))) (node (node (node (lf 11208351879) (lf 8265105220901695832128) (lf 11208351879) (lf 11208351879)) (lf 134702591025301) (lf 6241820749) (lf 3227943)) (node (node (lf 12147925125) (lf 8707601871202370748430) (lf 12147925125) (lf 12147925125)) (lf 1564843) (lf 7852564549) (lf 3514795)) (node (node (lf 1368227) (lf 101160438923296) (lf 1368227) (lf 1368227)) (lf 56630687948871) (lf 1957999) (lf 1008911876090257472)) (node (node (lf 3154485291) (lf 1098997064119550000) (lf 3154485291) (lf 3154485291)) (lf 16309215443) (lf 7986913385) (lf 9298167911833444024360)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265096203806836424750) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1433647) (lf 103367511432038939215151126) (lf 114852565098911132447113276)) (node (node (lf 1155085) (lf 828744803063103510) (lf 1155085) (lf 1155085)) (lf 135802505322663) (lf 1843423) (lf 3408193)) (node (node (lf 963870385950048390) (lf 828744798566613014) (lf 963870385950048390) (lf 963870385950048390)) (lf 1564735) (lf 15638257831) (lf 3416479)) (node (node (lf 88859811120685952352403462) (lf 972867685371478052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 127557845958792) (lf 62129722695761) (lf 1080987066810892384))) (node (node (node (lf 872488965) (lf 8855446060660679245876) (lf 872488965) (lf 872488965)) (lf 1071961176664260750) (lf 5973401685) (lf 8389402689)) (node (node (lf 9961448981879698046982) (lf 1044909887320227848) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 3825655849) (lf 15101296856) (lf 3359055)) (node (node (lf 10330573028833030750228) (lf 7969822184643240591382) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 1564831) (lf 7449976939) (lf 878307491728326696)) (node (node (lf 57727112241189) (lf 7969876235535350530084) (lf 57727112241189) (lf 57727112241189)) (lf 100344827939107644646129676) (lf 16443662515) (lf 7527091324072197799966))) (node (node (node (lf 4764803079) (lf 7896125303430559924288) (lf 4764803079) (lf 4764803079)) (lf 12148170899) (lf 1007699) (lf 3162383)) (node (node (lf 1147016) (lf 8707836057283482812428) (lf 1147016) (lf 1147016)) (lf 105565532897448) (lf 1990891) (lf 3424599)) (node (node (lf 86441664369572614550798350) (lf 1062939679260966944) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1728707) (lf 139104127639757) (lf 1080962874132160564)) (node (node (lf 57728185999369) (lf 8781695104366632828964) (lf 57728185999369) (lf 57728185999369)) (lf 62128917192781) (lf 1103514964915290292) (lf 8264916056523206393896))) (node (node (node (lf 13356032135) (lf 9298167925027583557696) (lf 13356032135) (lf 13356032135)) (lf 9002857885867424759956) (lf 16980386013) (lf 3457327)) (node (node (lf 1237015) (lf 972855590743572494) (lf 1237015) (lf 1237015)) (lf 4362575925) (lf 16443613413) (lf 3211625)) (node (node (lf 99517413531813) (lf 972885277557686304) (lf 99517413531813) (lf 99517413531813)) (lf 12027736550504384708614) (lf 13503521126143398363182) (lf 1080971125838446656)) (node (node (lf 11745452171) (lf 972885277557784644) (lf 11745452171) (lf 11745452171)) (lf 48933972254741) (lf 974905) (lf 8265006130714777223212)))) (node (node (node (node (lf 1597573) (lf 9298239972726016966702) (lf 1597573) (lf 1597573)) (lf 61026184060967) (lf 122610110881943) (lf 139104060407996)) (node (node (lf 1155205) (lf 107756703186971) (lf 1155205) (lf 1155205)) (lf 9076653869361651925142) (lf 1826975) (lf 3195205)) (node (node (lf 3825475607) (lf 738672805482364950) (lf 3825475607) (lf 3825475607)) (lf 4228309039) (lf 16577781959) (lf 3383707)) (node (node (lf 100616656707719) (lf 1098968476816900132) (lf 100616656707719) (lf 100616656707719)) (lf 15772262603) (lf 7584161841) (lf 1135030259721961539))) (node (node (node (lf 4630618117) (lf 864791189248278582) (lf 4630618117) (lf 4630618117)) (lf 35737416622125) (lf 6510288981) (lf 7584096321)) (node (node (lf 10671480971) (lf 747672308155727880) (lf 10671480971) (lf 10671480971)) (lf 3825639465) (lf 843843) (lf 3539279)) (node (node (lf 221195) (lf 1071939182068891670) (lf 221195) (lf 221195)) (lf 96716463925156082222497824) (lf 16040960235) (lf 864785697394393132)) (node (node (lf 31338833174537) (lf 9076689887159191650340) (lf 31338833174537) (lf 31338833174537)) (lf 1062962225558880396) (lf 8389566565) (lf 7822284265248361283614))) (node (node (node (lf 2617434119) (lf 954868679756595264) (lf 2617434119) (lf 2617434119)) (lf 8929043885775664726162) (lf 1810635) (lf 3522841)) (node (node (lf 14161191059) (lf 6125057700878335901710) (lf 14161191059) (lf 14161191059)) (lf 516147) (lf 1990819) (lf 3359067)) (node (node (lf 122058542669974) (lf 91262686642208) (lf 122058542669974) (lf 122058542669974)) (lf 11953940565910645915652) (lf 139104396091597) (lf 918841539252813888)) (node (node (lf 101716168319113) (lf 1044926379994775590) (lf 101716168319113) (lf 101716168319113)) (lf 1513271053890756686) (lf 7986667575) (lf 8264952085320225423400))) (node (node (node (lf 1122439) (lf 9298239989218691383372) (lf 1122439) (lf 1122439)) (lf 65424633159703) (lf 1810645) (lf 3309873)) (node (node (lf 47832446984211) (lf 738671705165398036) (lf 47832446984211) (lf 47832446984211)) (lf 8389107765) (lf 16443547813) (lf 3391851)) (node (node (lf 125906229502117) (lf 6789149506826970382372) (lf 125906229502117) (lf 125906229502117)) (lf 15637995717) (lf 132507192058031) (lf 954875276826345539)) (node (lf 59926672416805) (lf 102762974708232082422267924) (lf 958569) (lf 8265105209906579554348)))) (node (node (node (node (lf 1597575) (lf 864790089736650804) (lf 1597575) (lf 1597575)) (lf 91276186993368266130636814) (lf 135804116164759) (lf 16510730462)) (node (node (lf 1679501) (lf 101163324604464) (lf 1679501) (lf 1679501)) (lf 1515577) (lf 53332287299617) (lf 3227975)) (node (node (lf 2214764553) (lf 738672807629848598) (lf 2214764553) (lf 2214764553)) (lf 12953575599) (lf 7584161833) (lf 918821190502998046)) (node (node (lf 8486322024707362447522) (lf 828752496758816804) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1679437) (lf 132507124990184) (lf 8264898036627138740254))) (node (node (node (lf 10000375941) (lf 9298023804341949300790) (lf 10000375941) (lf 10000375941)) (lf 62125695672361) (lf 123709622509781) (lf 3482023)) (node (node (lf 11745353871) (lf 1098953083654111240) (lf 11745353871) (lf 11745353871)) (lf 532537) (lf 1925349) (lf 3342673)) (node (node (lf 14765490324) (lf 747687700647411744) (lf 14765490324) (lf 14765490324)) (lf 12953551032) (lf 16040943787) (lf 1008913530458210348)) (node (node (lf 26940786647049) (lf 1071946878650286116) (lf 26940786647049) (lf 26940786647049)) (lf 44535523106831) (lf 68727329169461) (lf 9298023791147809767454))) (node (node (node (lf 10134560903) (lf 1135012667535769664) (lf 10134560903) (lf 10134560903)) (lf 101716973740197) (lf 1810525) (lf 3473695)) (node (node (lf 1220629) (lf 7305649321597894688782) (lf 1220629) (lf 1220629)) (lf 1564861) (lf 7852597349) (lf 3539291)) (node (node (lf 6509830175) (lf 107756703318048) (lf 6509830175) (lf 6509830175)) (lf 14295801989) (lf 139104127393965) (lf 954870336271843392)) (node (node (lf 1044928033423917192) (lf 9002983976757023670310) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 5839151123) (lf 16577781975) (lf 963862685006020648))) (node (node (node (lf 1138699) (lf 1135039055815114830) (lf 1138699) (lf 1138699)) (lf 93696104730989123407757334) (lf 1826911) (lf 3359031)) (node (node (lf 118209782145171) (lf 7305649324896429572116) (lf 118209782145171) (lf 118209782145171)) (lf 1581245) (lf 7047274535) (lf 3482023)) (node (node (lf 8412526037914533249156) (lf 7969741127546529169444) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15637995657) (lf 1080995317913796782) (lf 123151745400899)) (node (lf 90673421238057828838834188) (lf 134704470204565) (lf 7852466233) (lf 8264952088618760306734))))) (node (node (node (node (node (lf 90117) (lf 8265006131814288850990) (lf 90117) (lf 90117)) (lf 1062944631225090188) (lf 65426780905495) (lf 1024123)) (node (node (lf 11476787339) (lf 9298167937122211463254) (lf 11476787339) (lf 11476787339)) (lf 135802102669463) (lf 6376054815) (lf 3391803)) (node (node (lf 819742003734659206) (lf 9002839851673342902292) (lf 819742003734659206) (lf 819742003734659206)) (lf 1548461) (lf 16040927463) (lf 3219847)) (node (node (lf 88859811120685952419553314) (lf 882795691481890852) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 127557845958852) (lf 7584211025) (lf 1080980466318344259))) (node (node (node (lf 1597587) (lf 1008905279020580916) (lf 1597587) (lf 1597587)) (lf 855780147877691534) (lf 1777753) (lf 1024113)) (node (node (lf 1171471) (lf 738665108095631368) (lf 1171471) (lf 1171471)) (lf 4362543159) (lf 123709958095064) (lf 3440973)) (node (node (lf 5972959241) (lf 9076536757075279380502) (lf 5972959241) (lf 5972959241)) (lf 1564855) (lf 15638241449) (lf 1080950779504255006)) (node (node (lf 26940786663461) (lf 9076626836764408348708) (lf 26940786663461) (lf 26940786663461)) (lf 100344827939109294114947140) (lf 1990771) (lf 7084360459103108497438))) (node (node (node (lf 13221798021) (lf 9298239977124063477814) (lf 13221798021) (lf 13221798021)) (lf 3691405331) (lf 778323) (lf 3326217)) (node (node (lf 9530605704) (lf 972854491231944716) (lf 9530605704) (lf 9530605704)) (lf 864792845495992488) (lf 1990887) (lf 3539285)) (node (node (lf 86440483642843358226989070) (lf 90165322481696) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 1614019) (lf 139104396091627) (lf 878307492533633076)) (node (node (lf 31339370061833) (lf 8781623046772594769956) (lf 31339370061833) (lf 31339370061833)) (lf 53331750412365) (lf 139104664330421) (lf 8855446048566051340318))) (node (node (node (lf 13355835527) (lf 8855401031261475225664) (lf 13355835527) (lf 13355835527)) (lf 134702322458773) (lf 8389369941) (lf 3309863)) (node (node (lf 14295408773) (lf 8781388847497343172622) (lf 14295408773) (lf 14295408773)) (lf 1466539) (lf 15906709733) (lf 3195235)) (node (node (lf 1400995) (lf 972878680487821344) (lf 1400995) (lf 1400995)) (lf 12027736550504854511682) (lf 62129856700463) (lf 1008913531800387648)) (node (node (lf 11745468587) (lf 1099005860212703280) (lf 11745468587) (lf 11745468587)) (lf 14430134419) (lf 7986913369) (lf 8264925065921484406828)))) (node (node (node (node (lf 1106053) (lf 8265105211006091182126) (lf 1106053) (lf 1106053)) (lf 26941189349415) (lf 103367511405016791359471638) (lf 139104597410012)) (node (node (lf 1155211) (lf 972859988789911574) (lf 1155211) (lf 1155211)) (lf 135801968320663) (lf 15101321375) (lf 3522881)) (node (node (lf 963870386419851398) (lf 82468741054486) (lf 963870386419851398) (lf 963870386419851398)) (lf 4362592311) (lf 16577847527) (lf 3441021)) (node (node (lf 100617059377319) (lf 1044925280483147812) (lf 100617059377319) (lf 100617059377319)) (lf 127557845942408) (lf 7584194609) (lf 1080987063388209219))) (node (node (node (lf 1409359877) (lf 9298167918430513791028) (lf 1409359877) (lf 1409359877)) (lf 1071961176664227982) (lf 6510288983) (lf 925793)) (node (node (lf 9961593097067773902854) (lf 738665108900970504) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 466999) (lf 843877) (lf 3408207)) (node (node (lf 10330573028832359645192) (lf 9002839852772854530070) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 1581121) (lf 7315742795) (lf 1008898686447255592)) (node (node (lf 31339370061863) (lf 891802891542118436) (lf 31339370061863) (lf 31339370061863)) (lf 130305886871693) (lf 16577880243) (lf 8264961087021922041886))) (node (node (node (lf 1543626759) (lf 8265060184905422045248) (lf 1543626759) (lf 1543626759)) (lf 16308936883) (lf 104576584825608356753915930) (lf 3244303)) (node (node (lf 1204243) (lf 6051198666989325418510) (lf 1204243) (lf 1204243)) (lf 105565532881064) (lf 1925315) (lf 3473751)) (node (node (lf 86441664369572064459407374) (lf 1071946878649925664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1613893) (lf 139104396091621) (lf 1008906383028650038)) (node (node (lf 101716168335497) (lf 9076843009546522525732) (lf 101716168335497) (lf 101716168335497)) (lf 1513262256791076940) (lf 1135041811574325428) (lf 8264925063722461151272))) (node (node (node (lf 1122313) (lf 9298239982621621616704) (lf 1122313) (lf 1122313)) (lf 9002857884217955877012) (lf 1843421) (lf 3506479)) (node (node (lf 3691241495) (lf 7969822180245194080270) (lf 3691241495) (lf 3691241495)) (lf 4362575917) (lf 15906676933) (lf 3228009)) (node (node (lf 99517145063557) (lf 118753162035232) (lf 99517145063557) (lf 99517145063557)) (lf 14430036103) (lf 16175194347) (lf 1135012670153392192)) (node (node (lf 15772016811) (lf 8707836088069808390212) (lf 15772016811) (lf 15772016811)) (lf 102762974726248130400632900) (lf 7986815065) (lf 9298023798844391161900)))) (node (node (node (node (lf 1138823) (lf 7084369478396991160372) (lf 1138823) (lf 1138823)) (lf 61026184060943) (lf 135804250415303) (lf 1139544861982818492)) (node (node (lf 11610988677) (lf 108856349032475) (lf 11610988677) (lf 11610988677)) (lf 9076626847213796245654) (lf 1843297) (lf 3227973)) (node (node (lf 5972959255) (lf 6789140491931134230550) (lf 5972959255) (lf 5972959255)) (lf 4228309023) (lf 16577781927) (lf 774706001822973982)) (node (node (lf 100617059360903) (lf 1107975676205858852) (lf 100617059360903) (lf 100617059360903)) (lf 13758980235) (lf 62129454063665) (lf 1135030264486920288))) (node (node (node (lf 4630683653) (lf 7896071254737473241142) (lf 4630683653) (lf 4630683653)) (lf 62125695688749) (lf 6510288981) (lf 3195139)) (node (node (lf 11745222795) (lf 6789149491433807593480) (lf 11745222795) (lf 11745222795)) (lf 3825639465) (lf 942187) (lf 3178833)) (node (node (lf 14832279693) (lf 8707836062781040951318) (lf 14832279693) (lf 14832279693)) (lf 106115624304824) (lf 15906726091) (lf 878307491996762156)) (node (node (lf 57728185999399) (lf 972867685371740196) (lf 57728185999399) (lf 57728185999399)) (lf 1062970472097464460) (lf 8389566549) (lf 7896071241543333707806))) (node (node (node (lf 4764917767) (lf 963875879145553984) (lf 4764917767) (lf 4764917767)) (lf 1482805) (lf 1827019) (lf 3359007)) (node (node (lf 12013723795) (lf 738668407435853838) (lf 12013723795) (lf 12013723795)) (lf 1007679) (lf 1597603) (lf 3391835)) (node (node (lf 122058542669966) (lf 828753594659684384) (lf 122058542669966) (lf 122058542669966)) (lf 14295867589) (lf 139104396091565) (lf 105558351306816)) (node (node (lf 128105521160329) (lf 1098969576328527910) (lf 128105521160329) (lf 128105521160329)) (lf 1513271053890756684) (lf 13798700558169410289718) (lf 7084369471799921393704))) (node (node (node (lf 11342520453) (lf 1008923970718318670) (lf 11342520453) (lf 11342520453)) (lf 93694038668630720082395158) (lf 16980353229) (lf 3375413)) (node (node (lf 47832447049751) (lf 972858889278324756) (lf 47832447049751) (lf 47832447049751)) (lf 8389107757) (lf 15369543845) (lf 3244399)) (node (node (lf 6641602578041397330052) (lf 7231871364596804927524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13356277897) (lf 16175194287) (lf 1008918477656555596)) (node (lf 59926672416781) (lf 102762974726248130400518164) (lf 958553) (lf 8855446056262632734764)))) (node (node (node (node (lf 1204363) (lf 7822284277342989189172) (lf 1204363) (lf 1204363)) (lf 91277957943850287122169870) (lf 135804116066455) (lf 16510730430)) (node (node (lf 13758734477) (lf 101160438923291) (lf 13758734477) (lf 13758734477)) (lf 35737953558581) (lf 6510288929) (lf 3293511)) (node (node (lf 3825475605) (lf 7969732112650693017622) (lf 3825475605) (lf 3825475605)) (lf 12953575583) (lf 13282160193960349040680) (lf 86866653634590)) (node (node (lf 8486285992611741450374) (lf 7969822192339821985828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 59928820162629) (lf 132507124990184) (lf 7084324430306089467934))) (node (node (node (lf 11074117765) (lf 8265105215404137693238) (lf 11074117765) (lf 11074117765)) (lf 11215908654132681343016) (lf 14564384981) (lf 3547567)) (node (node (lf 783713206178758790) (lf 7969822176946659196936) (lf 783713206178758790) (lf 783713206178758790)) (lf 466985) (lf 1990885) (lf 3293523)) (node (node (lf 14765490316) (lf 90163174998048) (lf 14765490316) (lf 14765490316)) (lf 565315) (lf 1071986469458493610) (lf 864786796906020910)) (node (node (lf 57727649128485) (lf 1098968476817162276) (lf 57727649128485) (lf 57727649128485)) (lf 61028331806735) (lf 139104664576213) (lf 963857187447881758))) (node (node (node (lf 11208302727) (lf 7896161332227578953792) (lf 11208302727) (lf 11208302727)) (lf 99517816152213) (lf 6510321749) (lf 3490079)) (node (node (lf 5704687637) (lf 738668409583337486) (lf 5704687637) (lf 5704687637)) (lf 1548467) (lf 7047258181) (lf 3318163)) (node (node (lf 6510092321) (lf 118753161773088) (lf 6510092321) (lf 6510092321)) (lf 125908377247941) (lf 9298240007368016167116) (lf 963875879145463872)) (node (node (lf 1044936279962468488) (lf 972878680487821360) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 102158438002440724053245970) (lf 16577781943) (lf 1008898681950814248))) (node (node (node (lf 80396297311661228071944203) (lf 8265105231896812109908) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 101717107957911) (lf 6510338135) (lf 3408183)) (node (node (lf 100615985488007) (lf 738671708118220820) (lf 100615985488007) (lf 100615985488007)) (lf 16980123837) (lf 7449927751) (lf 3252619)) (node (node (lf 8412526040113556504708) (lf 8560036937906308562980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15638143173) (lf 1974385) (lf 123158389325902)) (node (lf 130303739125901) (lf 8117540287063797563540) (lf 860249) (lf 7084369475098456277038))))) (node (node (node (node (node (lf 286725) (lf 8855301942174068244526) (lf 286725) (lf 286725)) (lf 1062952877763674252) (lf 103367511432038939215151174) (lf 1007723)) (node (node (lf 13624270987) (lf 9298239994716249522262) (lf 13624270987) (lf 13624270987)) (lf 135801968418983) (lf 6375989279) (lf 3350935)) (node (node (lf 963857191810515078) (lf 9002983966861419020308) (lf 963857191810515078) (lf 963857191810515078)) (lf 16980091053) (lf 16577798375) (lf 3375485)) (node (node (lf 88859811084653856798556166) (lf 891802890870849572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 118760544960648) (lf 7584210993) (lf 1008923970718318659))) (node (node (node (lf 7158066364012550996100) (lf 8265096207105371308084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1071961176664260774) (lf 53332287348821) (lf 1024097)) (node (node (lf 43432789794827) (lf 747672307484590088) (lf 43432789794827) (lf 43432789794827)) (lf 4362543159) (lf 15101313244) (lf 3457357)) (node (node (lf 5973155873) (lf 828744798566744086) (lf 5973155873) (lf 5973155873)) (lf 12819226783) (lf 16175145129) (lf 1134993975838007326)) (node (node (lf 31338833174565) (lf 7305793448880598712356) (lf 31338833174565) (lf 31338833174565)) (lf 100344237589254090412032012) (lf 16577896691) (lf 8264952079822667284510))) (node (node (node (lf 1105927) (lf 918839882334961728) (lf 1105927) (lf 1105927)) (lf 7717969971) (lf 1007711) (lf 3391755)) (node (node (lf 1163404) (lf 7969876222341210996748) (lf 1163404) (lf 1163404)) (lf 105565532897460) (lf 1892547) (lf 3359063)) (node (node (lf 86441664234464075638292494) (lf 972867685371379744) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1630403) (lf 132507057873101) (lf 1008905279020490804)) (node (node (lf 57728186064937) (lf 9002983975657512042532) (lf 57728186064937) (lf 57728186064937)) (lf 62127843434573) (lf 1135041812513980628) (lf 9298167906335885885470))) (node (node (node (lf 11208417415) (lf 9298122889031309770816) (lf 11208417415) (lf 11208417415)) (lf 6936804533563976614036) (lf 8389369933) (lf 3326247)) (node (node (lf 14295670933) (lf 9076536752677232869390) (lf 14295670933) (lf 14295670933)) (lf 104466222563498) (lf 16443580645) (lf 3309923)) (node (node (lf 1466531) (lf 1044936275599491104) (lf 1466531) (lf 1466531)) (lf 12027664488512300269574) (lf 61030076637231) (lf 1080969474624847936)) (node (node (lf 11611234443) (lf 9002983986652628320312) (lf 11611234443) (lf 11611234443)) (lf 1744981) (lf 974953) (lf 8264952087519248678956)))) (node (node (node (node (lf 1138821) (lf 8855446057362144362542) (lf 1138821) (lf 1138821)) (lf 26941189349391) (lf 103367511432038939215052822) (lf 139104597409980)) (node (node (lf 11610988683) (lf 972859991139221526) (lf 11610988683) (lf 11610988683)) (lf 7010591510958326464662) (lf 1827031) (lf 3547567)) (node (node (lf 2214780949) (lf 972859988789952534) (lf 2214780949) (lf 2214780949)) (lf 4362592303) (lf 16040911047) (lf 3473789)) (node (node (lf 96218610196615) (lf 1062939679261065252) (lf 96218610196615) (lf 96218610196615)) (lf 1663051) (lf 62129722499121) (lf 1080987068958376032))) (node (node (node (lf 2483101701) (lf 9298239976024551850036) (lf 2483101701) (lf 2483101701)) (lf 8781505959233624260750) (lf 6510288983) (lf 925761)) (node (node (lf 9961593105863866925062) (lf 6789140484234552836104) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 4362543157) (lf 827459) (lf 3440975)) (node (node (lf 10330573028833030750216) (lf 9076626829067826954262) (lf 10330573028833030750216) (lf 10330573028833030750216)) (lf 35737953509409) (lf 7315742763) (lf 1008913530189774888)) (node (node (lf 26940786663433) (lf 7969885242734605287460) (lf 26940786663433) (lf 26940786663433)) (lf 130305886822541) (lf 1108019665060905138) (lf 7527136360068471586846))) (node (node (node (lf 2617368583) (lf 8855355995265201438784) (lf 2617368583) (lf 2617368583)) (lf 12282388627) (lf 1827037) (lf 3326223)) (node (node (lf 10134659219) (lf 6051207674188580175886) (lf 10134659219) (lf 10134659219)) (lf 499763) (lf 1925283) (lf 3490135)) (node (node (lf 104464276177038) (lf 1098968476816801824) (lf 104464276177038) (lf 104464276177038)) (lf 11953940565911115702338) (lf 132507057823949) (lf 1008906378532118582)) (node (node (lf 128105521160359) (lf 9076870031144286797860) (lf 128105521160359) (lf 128105521160359)) (lf 1513271052884099148) (lf 2023543) (lf 6715425583125804515368))) (node (node (node (lf 1188972292462395396) (lf 8855446073854818779212) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1499191) (lf 14832804045) (lf 3522863)) (node (node (lf 5838725143) (lf 9002839848374808018958) (lf 5838725143) (lf 5838725143)) (lf 8389140541) (lf 15906676901) (lf 3309929)) (node (node (lf 125906229469349) (lf 1071975465952673824) (lf 125906229469349) (lf 125906229469349)) (lf 1035945575395639430) (lf 132507192090799) (lf 1135012667535679552)) (node (node (lf 8633859947400709554314) (lf 1062968266563715152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 102762089264516544363790356) (lf 7986815033) (lf 1008900880974069804)))) (node (node (node (node (lf 1204359) (lf 8264961099116549947444) (lf 1204359) (lf 1204359)) (lf 25841409253391) (lf 119311441649815) (lf 16577847519)) (node (node (lf 13758472325) (lf 118753161642011) (lf 13758472325) (lf 13758472325)) (lf 9076653869361651826838) (lf 6510338081) (lf 3162439)) (node (node (lf 3825393673) (lf 7231862349700968775702) (lf 3825393673) (lf 3825393673)) (lf 4228243487) (lf 15503777959) (lf 864777994370547742)) (node (node (lf 127005875364007) (lf 7231952429390097743908) (lf 127005875364007) (lf 127005875364007)) (lf 15772246155) (lf 111225344864161882050265136) (lf 1135039058432458864))) (node (node (node (lf 10000343173) (lf 8265006136212335362102) (lf 10000343173) (lf 10000343173)) (lf 35737416622121) (lf 729173) (lf 3293443)) (node (node (lf 10671480967) (lf 828737101985349640) (lf 10671480967) (lf 10671480967)) (lf 466997) (lf 106994141370981130044981282) (lf 3211601)) (node (node (lf 12617678988) (lf 9002983967960930648086) (lf 12617678988) (lf 12617678988)) (lf 12953567420) (lf 15906726059) (lf 1008900885470511148)) (node (node (lf 57727112241161) (lf 1044925280483409956) (lf 57727112241161) (lf 57727112241161)) (lf 1062970472097415308) (lf 8389566517) (lf 8265006123018195828766))) (node (node (node (lf 4765048839) (lf 1008911876090347584) (lf 4765048839) (lf 4765048839)) (lf 93091568025198314593337380) (lf 1728715) (lf 3408159)) (node (node (lf 14161207443) (lf 6789140487533087719438) (lf 14161207443) (lf 14161207443)) (lf 417835) (lf 8929278100447367282850) (lf 3440987)) (node (node (lf 999903581552427150) (lf 1044926379994693664) (lf 999903581552427150) (lf 999903581552427150)) (lf 13758931077) (lf 132507057627309) (lf 107215269249088)) (node (node (lf 828755251310133384) (lf 8560118003799113007142) (lf 828755251310133384) (lf 828755251310133384)) (lf 1728595) (lf 16577880279) (lf 8264961092519480180776))) (node (node (node (lf 1122437) (lf 1080987063388209230) (lf 1122437) (lf 1122437)) (lf 93696104730989123407855638) (lf 1810637) (lf 3424565)) (node (node (lf 100615985488019) (lf 6125057704176870785044) (lf 100615985488019) (lf 100615985488019)) (lf 12953559221) (lf 7449944167) (lf 3309935)) (node (node (lf 8412526040113757855906) (lf 7305658340891777351716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 15638143175) (lf 16040943791) (lf 1008918473160097859)) (node (lf 59926403915789) (lf 119311307415701) (lf 958521) (lf 9298167914032467279916)))) (node (node (node (node (lf 1335435) (lf 8265006135112823734324) (lf 1335435) (lf 1335435)) (lf 91277957943849737030778894) (lf 9076798002144061571270) (lf 16510599358)) (node (node (lf 11610988677) (lf 101163324801080) (lf 11610988677) (lf 11610988677)) (lf 3825655861) (lf 6510223393) (lf 3342663)) (node (node (lf 5972959253) (lf 8560027923010472411158) (lf 5972959253) (lf 5972959253)) (lf 1581247) (lf 16175145191) (lf 1008895937332641822)) (node (node (lf 8486322021408760414342) (lf 8560118002699601379364) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 44535388872717) (lf 16175186156) (lf 8264916051025648255006))) (node (node (node (lf 13221601413) (lf 8855401025763917086774) (lf 13221601413) (lf 13221601413)) (lf 11216124835161333678120) (lf 15101272279) (lf 3178761)) (node (node (lf 9597722761) (lf 738667307924226060) (lf 9597722761) (lf 9597722761)) (lf 106115288719541) (lf 1876163) (lf 3375445)) (node (node (lf 120958896734348) (lf 828752495148040224) (lf 120958896734348) (lf 120958896734348)) (lf 581699) (lf 1941613) (lf 864786790463569966)) (node (node (lf 31338833158153) (lf 1107975676206120996) (lf 31338833158153) (lf 31338833158153)) (lf 61028197523471) (lf 139104664576181) (lf 1008893184392675358))) (node (node (node (lf 13355786375) (lf 8265096213702441074752) (lf 13355786375) (lf 13355786375)) (lf 134702322573461) (lf 6510321741) (lf 3522847)) (node (node (lf 12147925139) (lf 7969732108252646506510) (lf 12147925139) (lf 12147925139)) (lf 1548459) (lf 7852630117) (lf 3375457)) (node (node (lf 319523) (lf 127550328537120) (lf 319523) (lf 319523)) (lf 8412670172895966150788) (lf 8855504637150434525356) (lf 1008911876090232867)) (node (node (lf 1044936279962452104) (lf 1044936275599491120) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 14430150867) (lf 16577650871) (lf 8265096200508301541416))) (node (node (node (lf 9597722763) (lf 8855446078252865290324) (lf 9597722763) (lf 9597722763)) (lf 105015777091735) (lf 6510338127) (lf 3424567)) (node (node (lf 118208171532423) (lf 8560027921910960783380) (lf 118208171532423) (lf 118208171532423)) (lf 12685058221) (lf 7986798663) (lf 3309943)) (node (node (lf 1368103) (lf 8707610890496253411364) (lf 1368103) (lf 1368103)) (lf 14564237449) (lf 62129856946257) (lf 1008922875703066708)) (node (lf 130303739076749) (lf 1761367) (lf 860217) (lf 8264961095818015064110))))) (node (node (node (node (node (lf 548869) (lf 9298023799943902789678) (lf 548869) (lf 548869)) (lf 1062952877763625100) (lf 103366625961301253300994070) (lf 2072701)) (node (node (lf 909820592747806859) (lf 9298240000213807661152) (lf 909820592747806859) (lf 909820592747806859)) (lf 135801968418967) (lf 15101321431) (lf 3375425)) (node (node (lf 963870386419851410) (lf 738672804677025814) (lf 963870386419851410) (lf 963870386419851410)) (lf 2072765) (lf 15638257863) (lf 3391869)) (node (node (lf 88859811120682653817520134) (lf 90165322580004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 127556637982856) (lf 62129856716849) (lf 1008923977362178134))) (node (node (node (lf 1089541) (lf 8265105214304626065460) (lf 1089541) (lf 1089541)) (lf 1071952929991475342) (lf 5973401685) (lf 1024065)) (node (node (lf 43433863667727) (lf 828737101985218568) (lf 43433863667727) (lf 43433863667727)) (lf 3825655849) (lf 15101313240) (lf 3490125)) (node (node (lf 5973155849) (lf 7231952421693516349462) (lf 5973155849) (lf 5973155849)) (lf 1564847) (lf 1080992019110461608) (lf 864783498371137576)) (node (node (lf 22542605918217) (lf 882795692287361060) (lf 22542605918217) (lf 22542605918217)) (lf 100344827939109294114947084) (lf 16443662547) (lf 7084369466302363254814))) (node (node (node (lf 2617319431) (lf 7822338327135587500096) (lf 2617319431) (lf 2617319431)) (lf 12282405043) (lf 680011) (lf 3457291)) (node (node (lf 1163400) (lf 972854491232206860) (lf 1163400) (lf 1163400)) (lf 101717040857256) (lf 1892515) (lf 3408215)) (node (node (lf 86441664369572614550798358) (lf 1044925280483049504) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1663171) (lf 132507057873069) (lf 1008913530995081268)) (node (node (lf 57727649128457) (lf 9076770951952484466724) (lf 57727649128457) (lf 57727649128457)) (lf 62128917192783) (lf 1135041812513849524) (lf 9298239963929923944478))) (node (node (node (lf 13355901063) (lf 8855446067257749012544) (lf 13355901063) (lf 13355901063)) (lf 9002857885867424759972) (lf 15101305045) (lf 3457325)) (node (node (lf 954862087049461892) (lf 828740400520232974) (lf 954862087049461892) (lf 954862087049461892)) (lf 1548349) (lf 15638241445) (lf 3178857)) (node (node (lf 29140078370853) (lf 1098979471933243424) (lf 29140078370853) (lf 29140078370853)) (lf 12027736546106338197510) (lf 13503521126143666995246) (lf 1080969471201927232)) (node (node (lf 15772000427) (lf 9003083065844430651448) (lf 15772000427) (lf 15772000427)) (lf 64327403610181) (lf 974937) (lf 8264961094718503436332)))) (node (node (node (node (lf 1204357) (lf 9298167915131978907694) (lf 1204357) (lf 1204357)) (lf 26941189316623) (lf 119311441748119) (lf 139104597278908)) (node (node (lf 13758472331) (lf 101163324604448) (lf 13758472331) (lf 13758472331)) (lf 9076653869361651925158) (lf 14967038111) (lf 3178821)) (node (node (lf 2214780937) (lf 6125057705276382412822) (lf 2214780937) (lf 2214780937)) (lf 4362592287) (lf 16040911015) (lf 3506557)) (node (node (lf 127005338443943) (lf 1071946878650023972) (lf 127005338443943) (lf 127005338443943)) (lf 5302231115) (lf 7584161873) (lf 1135030262339436640))) (node (node (node (lf 4630585349) (lf 7527136373262611120182) (lf 4630585349) (lf 4630585349)) (lf 26941189365801) (lf 729175) (lf 794689)) (node (node (lf 9961593105864873598982) (lf 738665111048454152) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4362543157) (lf 827427) (lf 3457359)) (node (node (lf 253979) (lf 972859988790345750) (lf 253979) (lf 253979)) (lf 4362543153) (lf 109412288176133265261412394) (lf 1134999476013858856)) (node (node (lf 57727649128487) (lf 8560181053094384680996) (lf 57727649128487) (lf 57727649128487)) (lf 990904631520952460) (lf 2007157) (lf 864777995108745246))) (node (node (node (lf 4764852231) (lf 9298077853035035983936) (lf 4764852231) (lf 4764852231)) (lf 16308953267) (lf 1810643) (lf 3424537)) (node (node (lf 12013707411) (lf 738668406630514702) (lf 12013707411) (lf 12013707411)) (lf 499755) (lf 1990851) (lf 3539287)) (node (node (lf 122056462221454) (lf 1107975676205760544) (lf 122056462221454) (lf 122056462221454)) (lf 11953940561512599404548) (lf 132507057823917) (lf 918839882200670272)) (node (node (lf 128104447402121) (lf 828753594659766310) (lf 128104447402121) (lf 128104447402121)) (lf 12396716473473078771788) (lf 7986798679) (lf 7084360464600666636328))) (node (node (node (lf 11342520455) (lf 9298167931624653324364) (lf 11342520455) (lf 11342520455)) (lf 65424633258023) (lf 16980353237) (lf 3244337)) (node (node (lf 5838921751) (lf 9002983963562884136974) (lf 5838921751) (lf 5838921751)) (lf 4094074925) (lf 16443547845) (lf 3342697)) (node (node (lf 99517413499013) (lf 747687701318516772) (lf 99517413499013) (lf 99517413499013)) (lf 14564253893) (lf 16175194343) (lf 1135014321366990912)) (node (lf 26941055131685) (lf 102762974726248130400632852) (lf 7986683961) (lf 8265096202707324796972)))) (node (node (node (node (lf 1335431) (lf 7527136372163099492404) (lf 1335431) (lf 1335431)) (lf 61026049777679) (lf 135804250415255) (lf 16577847487)) (node (node (lf 1417357) (lf 90165322481691) (lf 1417357) (lf 1417357)) (lf 9076653868811560468630) (lf 6510288977) (lf 3211591)) (node (node (lf 5972877321) (lf 7305649325995941199894) (lf 5972877321) (lf 5972877321)) (lf 12953575607) (lf 1908841) (lf 878307491057238046)) (node (node (lf 6715398561535624495238) (lf 7305739405685070168100) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1053954476615417994) (lf 132507192107241) (lf 1135039060579942512))) (node (node (node (lf 11074084997) (lf 8855301946572114755638) (lf 11074084997) (lf 11074084997)) (lf 35737416605737) (lf 794713) (lf 3449251)) (node (node (lf 11745222791) (lf 1044909887320358920) (lf 11745222791) (lf 11745222791)) (lf 4362543145) (lf 1892581) (lf 3244369)) (node (node (lf 14765162636) (lf 9076770944255903072278) (lf 14765162636) (lf 14765162636)) (lf 12953567416) (lf 16040943819) (lf 1008900880973979692)) (node (node (lf 31339370061861) (lf 1062939679261327396) (lf 31339370061861) (lf 31339370061861)) (lf 61028331806791) (lf 7852433461) (lf 8855301933377975222302))) (node (node (node (lf 9597689991) (lf 1080969471202017344) (lf 9597689991) (lf 9597689991)) (lf 93091568025198314593337364) (lf 122060556353738) (lf 3440927)) (node (node (lf 945853788350218387) (lf 7231862345302922264590) (lf 945853788350218387) (lf 945853788350218387)) (lf 94905178124558540946620442) (lf 1876069) (lf 3490139)) (node (node (lf 4362346527) (lf 101158828245024) (lf 4362346527) (lf 4362346527)) (lf 15369674949) (lf 139104127590605) (lf 954868679756505152)) (node (node (lf 1044936279962468516) (lf 9002839861568947552294) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 5839167571) (lf 16577880247) (lf 8265006128515753967656))) (node (node (node (lf 1384585) (lf 1135030259721961550) (lf 1384585) (lf 1384585)) (lf 93696104703966975552176150) (lf 2072797) (lf 3506485)) (node (node (lf 118208171532435) (lf 738671705970737172) (lf 118208171532435) (lf 118208171532435)) (lf 12953559213) (lf 7047274567) (lf 3408241)) (node (node (lf 8412490009117514285188) (lf 747687703466000420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14564253833) (lf 16040911023) (lf 1008918479804039244)) (node (lf 90673421238059478307651596) (lf 134704738771093) (lf 7852597337) (lf 7084360467899201519662)))) (node (node (node (node (lf 1597579) (lf 8855301945472603127860) (lf 1597579) (lf 1597579)) (lf 131403384971407) (lf 8191327264458147414166) (lf 15973728446)) (node (node (lf 13758472325) (lf 6789068426640514777096) (lf 13758472325) (lf 13758472325)) (lf 3825655861) (lf 106389051217826615441096736) (lf 3375437)) (node (node (lf 3825377289) (lf 8707601875600417259542) (lf 3825377289) (lf 3825377289)) (lf 12819292335) (lf 132506789404841) (lf 1008893184392585246)) (node (node (lf 8486322024707295297670) (lf 8707691955289546227748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 59928820162573) (lf 16175186152) (lf 7084333437505344225310))) (node (node (node (lf 11074183301) (lf 8855446061760190873654) (lf 11074183301) (lf 11074183301)) (lf 1466419) (lf 123159866687700) (lf 3211529)) (node (node (lf 9530605704) (lf 738667310071709708) (lf 9530605704) (lf 9530605704)) (lf 101717107974313) (lf 1876131) (lf 3391829)) (node (node (lf 1302559) (lf 882795691481792544) (lf 1302559) (lf 1302559)) (lf 614467) (lf 62129722466349) (lf 1008901984982138926)) (node (node (lf 57728185999397) (lf 8560262117887677497380) (lf 57728185999397) (lf 57728185999397)) (lf 100949364644900102929465358) (lf 139104664461525) (lf 8265096195010743402526))) (node (node (node (lf 10134610055) (lf 9298113881832055013440) (lf 10134610055) (lf 10134610055)) (lf 103916265447589) (lf 8389402717) (lf 3162407)) (node (node (lf 14295408787) (lf 8560027918612425900046) (lf 14295408787) (lf 14295408787)) (lf 1564851) (lf 7315693637) (lf 3408225)) (node (node (lf 1351843) (lf 891813885987192864) (lf 1351843) (lf 1351843)) (lf 1630279) (lf 9298226494919463764140) (lf 1008911880586788928)) (node (node (lf 1400875) (lf 1098979471933243440) (lf 1400875) (lf 1400875)) (lf 14295916691) (lf 1112522164304265398) (lf 8265105207707556298792))) (node (node (node (lf 11476770955) (lf 9298167936022699835476) (lf 11476770955) (lf 11476770955)) (lf 101717107859607) (lf 6510338079) (lf 3506487)) (node (node (lf 118209782210711) (lf 828743699055116308) (lf 118209782210711) (lf 118209782210711)) (lf 1548469) (lf 7986798631) (lf 3449251)) (node (node (lf 30239724216359) (lf 8781397866791225835556) (lf 30239724216359) (lf 30239724216359)) (lf 15637979273) (lf 62129856913489) (lf 1008922871206674499)) (node (lf 846771849111306380) (lf 65426915254343) (lf 729145) (lf 7527136368864564609070))))))
set_option maxRecDepth 524288 in
private def p15822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c34287010dc61a7452989bd0a0a2a7426485a3096a15944dc85970af10dc6024833d0cca197c34287010d3a18f41b4806d085e2a8c4d9411f80920cf40b085091466073448c819d050226f414a85e70d2a26cc380863d154903c602485ff13662a8c03686430c8218f434286db0e021a7433180f112ee140452989bd0a0a2abc54e40f18bfe26cc078834f022a047c48c88fb082e28aa1a7c28b0a5101e64da89b700f20dd44d9863312ee011c295899909fe18fc381869109620dc44d3833b005e0d441a78a8b07d214b41f283a1137623ec4de88bf04c209c401c8a791231191610889868a5b0cec29644ff80da00bc2c544b1808e057431f86410e061b6c3488663030e12c427f89bd06e2269c296c02f06a22a2c1f4852d1376098447d463386ea26cc28381610a5626640e6819d0502185e2f389bc8c2b07ac172458b86e2269a296c02f06a22a2c1f289bb09ca29da295c375033f17fc4d94079936e26d44d5833d00922a3c551806d0c86190434286db0d3a198c03c826d019625dc0cf8999050209fc4de82951231067e4da819f0a53045448c419f80922a8c03686410db6198c03c826d019625dc3388aab01e317a44de40cb82ba14040c3407980922a8c03686410db619c433186430d0a1a7431f87030c660cf403580cb12320a544de858b12ee0574280818706d206144c380f10412083c108800911b626e403c86170c2a054405d40cb8c821b6c338863f0e061a4431e8701033e26640658aa912ee08ee2848a328197190436d86710cc6190c342869d0c7e1c0c31986e3067a225c2828aab082e25dc2ef810902ba140453485a3019612d41b48185130e0024294852b0a5a120410783bf0d56032438480890c8a01ea0cfc33d156226f427e8a5312ee261c556850902c2261c0cf8209047a08ec29f8a89069e269a558c505082e177c557c5a50beb17d44dd4aad865a250a2c5c50902c206740cf81cd0412261c2c58998955714240b08a33051626640cf8209130e162e2c5832f04792aa6280833d0c861a1434e836907fa041c553c32909221872552c06d154700bc550c37b134d17ce2f989ba953f083c0c24a9d867a0574280818706d209b41fe85de95370cf427e83ff06d12a661948a97892205422f8c6c50d2d1046342869c881f17c44dd40a98bca26f2003c6db0cc50016208840f08ad0006032897700ce26ac280805f11b6000c0008005000e083c0548185027e1994342869d06d20ff41ff8107152b0a0c4de4a93805e2a464d3837b151f26cc0918942951b13242e24a8b867613841f38350951322bc1bd8127824e26ca543c3dd084125961f4835091e7043c4a1448784e2121a330c6010bee266413089ba805b00b401488be852b13f4201836885270a4c16f8294890f057424340a982ba083c0c280a90cc2192e37d864a8943002c082448789f201440c3446788ce121c25048a9889a0c8c30e410b823e049c47941078216005408341c9915207244a381bd12c907260e081c9127922a645488a7037e228a2e5c15f007605ca2e3c5cb0976171a333c6f90ccd2a162da85b710bd2a0e16c8a818916054a53fc321064a067a53ec31f051929ee066810494f303340734a778b4a172253ac31b0669257616b895d0e09035606a845694e7037c5374a7182c212a6289819e894f12a422684a68cfb1bfc33e44ef868613bc1ae847107f204e2537c471027129b60b181e50049295e0248a5694d708242bc4a698a020d9e19e836694cf0cf402a836894cb091c1724a6382c2143c26a4a618d1618f252fc1cb0a1e016c0cd466f8df619ba52ec51b030a296e34586e694ab294c52a806c94b325543594a57867a0d9c036869514ab1c0431e46c18dfe1b02529c33d02ba197c34a81870ba20da24aec7110d010d8e19e836292ab1c0434a495192a225744aa81a3128d25760dd81af1271254649d895d03522542528c33b09b60d3a2d3c5a708ad170e2e1860e949f0ca40a84a4d89220ca430f4a4b88da0d4c1d74a49891a177430e4a478c360a041154a45825e0c4c0758146829304bc18a80a70291290e2df85bb09a929062448a3f863a187a51ec409147718dc32b4a3988e6184219cc60f0c22169427484d4866f0ce416c8336946f019c51b464f8dfe193a51bc345083614441b64a35864e1882519c16104fe07340ce4a318646186a517c5110b4a0a0c2ef424f849e0b921d9c46d07650a3e123828e945b006c0824a2b819a0422514c3dd08ad286e2d285de8fdb11fc24287ec8ca7286c3294a278c721962512c19f0a1e144c3104a238a260672510c161033d287e0698102943b03340814a1b8e221b7250cc0e301be009250bc1e3045128561a2836c94270d1428a836c9423058428a819e941f0be419a4a0d85f60cd2354c7110d51282e2d285c48d8b1c0c34846af8e221b1231cc6390d5d1b3637086cc8c6f18dc3644a0988ea281e17c813a814311d40504a0388ee280a502c6910e061ba2501c307027528060f1822493ff058c0b282e493fb078c102422d814608b24fdc16905fa07fa06ac0d502a10d261a3834908ad0fbe21383d707dd27e61eb840893ef078c17e82e48d171c0432f463b8c761a2a336c63b0cd919a637c866893eb033401247078e121c1a4f9c68713e31c44329465b8dc2196a4f7c2f50665028605083030275) (ReplayFast.packedGroup 6 0xdc60278370881f10e423340cb80aa032a1cbc16114fd0d760b08a5e84a301545344149890a05220f6c16303d9066e0b0819a833305840cc423b868e0e5a0bdc15f02f505e60af817882eb057c0ba417782be05da0cbc161032d081e1a1835c84070594128417382be05ca0e3c06509c104ce032823a81530c8c524405380d22842003c04f00aa2342000c0011356001c02a856512ed001616382f505910006002800106ee26ca016c0b10049000601680010c0217ac2fb8999137a26ec20d8a2e805b00040168999000a2464054805313560ddc27f40a9805a04ca028c20305ba081a016c02d000a01444d9891900a60ddc4d5402d800a014401689b280a30014028811f0c2d014648c8977038e014405441338152168a08ac033095902a6002802d86ee001e000852d130e00040548115005a26640038001135613dc002811f082e0a0c4bb81af0a52103a003c9190822261c48c89ab000215944bb81af000e26f409984d709b2136c08a89bb134e26cc1fc85a50cc21722099c9ab000206bc27b833d02661a1433280cb01de141a2b2c005000200b44cc811f015114b62fd89b2823f016c0e5811e8a571a143324115800a000426d81148267000427b86ef026514a60ae82110b022972283c3690d361b6c37685910a3513fe30089b289c305841458a22826704cc28d44b18412041c09f80ae823f058408f440f881e26e2257c7090d7d12b619d84db12c9071e0e389b2895301a4509435186760d420c3c15d030d00160028986881f0004285840e86eb01940b0828b0951001600281c78bf60002020c44b0d921bfc36a4005800a26cc0208001082602a2020c005095a01020cec08108ad01064de8511018e018c50a4005936622bc4d58049000213dc19e8005038e06744bb802d133201041fe83690d361a5436d87010cc618f4065826d058e23cc48c8417137a17844dd826111f603c6015806c808322bc2b284af123200b44cc8001000a145c066838707ea01040738261137603c42f089bc81e30a0c07882c902120c6c02f837486db0bd419a419d935622bc024800109ee0cf400281c702c200b44cc836d07fa0da434d86db0ce212bc48c806504fe067416481970a1e0cac10489b90b0208f208fc513023d0db60168999115e12bc258891882671644000402d8bfa0002002c0010a2e0764257891900ca00141a28515082a0db2002c0010a2e0774257891903b201940b088af038e26ac19e84f700920e1c1a184b107fa0da434a87010c7a14b447d80cd00820094036802d0266020400244b184fe019425844b386a610fa258c109019a1592257c8f3115d12b62f28000881f286c20741cd8e02192208bc6fb0de5019e24484a4804f1c4434082d6800326d4013800100ba22bc03381171231000601389b5000201642568918824f0c7419a411586fa269a000c9b5004e045445781cd12ee26ac28081270002261a1bac417020e011624881528003017c46d8045035a0dd432f87010c7a01b4551800113650dd60ae81ad153d049e25888ae822b049c08a437189f60ef41b34115822a017c0634115923222bc08a8998839b01840634027804e22bc4da83791356009c45789b5024e074c2568919047625dc1c0837f1366269c2808055067a01d44a1811d11f603341ba83690d2e1c0c34881cd117e00c454589bb04c20b2c0738471140d073602a80bd130e236c10781cd05920dc408144ad870226cc0898942882323ec086894286eb0ff41ff8a9502110dc6084848f0636054a1a7c50514350736280815d04da0a0c0c489bd0cca104454d41c38c961a620cfc471026d049e4cc8381033d03c620b8283020d001e19e8271052a032c003869a804f26d401380f10b1603c42848371133228cc48c8127134e137c4db81c31356045e1ba8116824f0dec08b40f181e2049c1ba8617136503c625584b3024e12bc0e68977008e13fc32086db0cc603c40c241cd824e141c0b081cd0a56049a144c28505120b92093c4ab1356012429489ab024e2a3c02484b3154601b41a7897709c2261a1a7c9bd009212b4551806d0c861a1434e8295123228cc2f48998824f26ac259834f024e25dc024898709c22a4c03644e1895e12ac32086db0cc6061410482111372165c03c412782c2049c0e6434f809212b42558aa300da190c32086850db61a74331836907fa0d3c4bb8a9d0b4a26ec2708aa0869f05840e685f50b4a0d3c2ef45298a1214144bb89bd151e2a8c52a44b3936e137c5484027936a14a401341c38c6626f427e8049067a138c0d085270af6165c4dc8987038606b44cc8977146605840ce819b123209b4104829508061a6c36d86f50dfa159c25985d28c6706842828987038606b44cc8977050217ce0b0819c8b47067c4cc452986e22664294858b92ee06b44c3456591f614b608c89428a53142451984b191e6246208bc11713650dc60e18986804f26d4013837513660dc430b40f181e208242838987042201e44dc43e98a6215721b8c37513660dc44bb804709fe18fc38186910bfe2664296858a86e3141c0b0852b039b26640e6811f85020672078c5970c8a26e203cc5310af1009e4da80791356138c0788999023e25dc1b88027005e00ac0168aa3134e23ec4d98343075a0d741fc85f286e314040ae804906e20614104833d00da295c31f86430c7a)) (q (ReplayFast.packedGroup 6 0x824000804f077206bc4e1898909f6161c1b88699022e15a20d7c499024a268c4c089a11536161c3224189877212640c186990c96136402583d1124215f448f4183809e0dc41b284011241044603b8007030626742f489cb038e04420c1c00700b601e403b8001035e060c0c441af8772013c27b83670d32192c28981c7033608240258183122106264c085ed1325060e02783b9093a191a055c6470155045602789931222012c0e1829480f3001c03c81150306062408f85e5136100160e5805b04fe065c08382c9000a0c640a9844d027106262fe8996830f14e403fc07f03d9060e00383770bfa266c08f85e5138d01e6003807900ba26bc35c894102660eea025c04b0dc9045608a89af070226b208ac37706f226fa026c04d128d02ae30085eb1302047c4c940798a2e108c02e86d707050176003805b1425013636c85eb023e253a003c04d11a2000403b805d11b2001c03c88dd00ba2364469838111be164c1be88d70a0206bc32486e70d16061c13685fd11aa0b24002812680f3000403b804d11a2234c02e88d900f2140400388cf0932197c0e285fb11be0dfc46b859711c20e6c26f83d30d6a1acc3628955069a109c1b440798b2616342c388df11c2165c471405d91a60ddc1bc805d06e6237446f88d709f206bc2c986490dd21b9c362868b022a232c50a85110a1a23944718487042223343538182809b09f40278001077201dc026896f127201e44bd838106fe25e44b9849901560f4435a86b30d8a25541b3837106ca12ac4bf84270b2e0d341cd897c815700042c6858712fa165c4bf40799272013c1dc84f70b260d9c34b86990d8a192c26c83d1092612644bc837d12e6136c21f83e506a2000c01980ab11ea04fc3648674809b000413e804f077201dc28084110d321a74325852b009a0e041bf8079041e02bc18d8217031225140a0891a8313013c208869d0a561404107818904da0ee434c864b063602bc056800309b21a5c3628a8b04a20f4424c8271120d09462c6858704a20f2c2cb8141129109c6138834e8797165c48f4251929605044904217927e050448a407988221a74295869909b2192c1dc893b1312260c24c825107a20e6c2bd898d00f2044c48840798a02013c18d8209042e263c2818078809b09f400084110d3a14ac34c864b0a02013c1dc83cb041e0134057831b035e19e21e5c27d000224ec4c584110d3213641dc858f0dc10c6e2fa80ae84fb09f44ba86b706f21b6a13ec31b07020de44a089ad04fa0eee089891684fb0c6c1c08379077626b44a08059023a09f447c43bb8d7226b218dc00106361a941a583bb135e19c44c286090a5e192452d865087770ddc4c489bf035e198218dc31b0bf61afa18dc63f07960164000807706e60eec31a8951093217dc376810705920c6c0a9848b085e21ca376c2830d03179c4e545f7835e17ac2fb8993145e264231ac4230002198431a45f5827e17d40c44635928e18d408e88fc8c7f1b64340863f0dda044c48946ed8c020446088891c8b2f140c27185970a4d1b960a080ae869f253c1a7894c84fb29ec515827d00891b8e1f28493087d0eee02e83ba8d031a044d746e1893a0f4235bc97506ee25e2352c6a506ee1ada352c9ad06e626a21ddc3bb0d4a28542f585110a1a273236dc5fb12f51b664a3860112791b5e1b983cb8bf626ba128c25114b20f2a36ac32305c91b4e26c83d28da30b7409d46c980b229ea13dc27b02111afe48e8113128d1aee2868a148c6b18d43ed842d0fb11ae62ff8996836717fc4c0404d809a06ca35bc37d1349198627c85fb131226a432885930cc11aae19480448c7f28dc31f46a784da28aa352c3bb142a14344e446a18c92180446b837d11b9190652c83cc806300c432043cf8b1a0f3a297c4f90a0226ba1e7c0af079e14bc35c469b829a0c8419281968d2b0be409c469392360ffc49146918492035a0d5c1ab133a25c40d789808d1b00c427b86410be317c41b4468589b21a4a341c48b029d1a0630089968c7f18fc4d185eb133919e648e8141128d19d648781411271198e48981411279002600486628ce326bc4ba81af1309199650286488cc3296c324464d8af6193232fc64504a1197627b83668ca3013410784f90309193626c83d08c93136c28d464789ee164c1b3864594b20f42321c5930b0e2722320c39d14a118fe2f78601139518f6045802483671044280820f036518d60668a7b02120c84540463388d604da0e2c3b9076e238a0d9c69d0a5606120d5c1b3131606ac4bd41b3836607144b746178a1e066a304c9850b2626ba2fac26d020d174e02a8a9c8b470c8c523459182c2289214ac33d0529042e090810a828704bc0a1458b8c0618221a6c33b0699052e097814a828f04bc0a34145825e05120c4c15d03110da619e8368830b05740c2418382ba060a1b2c33d06c91606346865c8acf1a3432844398dc210e22b2c6e10d4d14be342864c8a5b1a1432143db8db60f6a004c6db001101ee37c807a8a531be435245078dfe19d226bc70909ad106e384841a85af1c2416b44ff8e121a82233c71108cd1386388867889b31bec35b44d78de214ba25ac6e50969112e36c844a895b1b5422544678da2112a21cc6d70895106e369844a87b71aec1ed42d78d060b5a03dc64700f5002631a80088823140402a83b906cd) (ReplayFast.packedGroup 6 0x1a9e00d81088d4b188c43346a180b6065a34dc08303d9096612c82e48d2f124419486208d27039409e46818aee135233cc5d709a919c623886708ceb15d40a046658ac22932302c32105c915b62c0866486cb0bfc1b2450d82da077226bc2ff027111a60b481dc884b15b42b884d483df0bbc0f7427b88f610920a2c4830289034e069827a87b70d041ed41318c0a135a03dc13100f5084602a821088070bcc286427f860609fa1b2c47106c90976234840283fb13b40fe40cf84ba033a338c139027601f450c466f831629f2336ca3d028d19ae24180ed028d109621289f88ccb0e3c230844a8cc70184538455988ea04ea1cbc55914710b4619385730c3509e6194814c83fb00ec0fe817a84ef09e4168827683870e5c0a840cf819e070a330c0591455197e02f80ba830b140402a868b14d6061232dc00b0175194603080ba8267015c064406980d204ca326c53114c5192e0b781fe8c9301dc29283868c8f01dc0ec414581da05122e1c46f0602170a2a6c5450a9a1352320ca030072164a31fc0f701fa00921fdc3dd08760fea31ac1e90451185e2a5854309a918262de85c109a91806190848f01fe0542261c4c3096e17222fec32101f6053204fc09f0279115622a8453084117de05b80c68b2711dc2c945f588ee0c1c307425588ee0952115c4f102f5089e11582e1044d07de11781e103ed119e1eb84668bdf15cc2f644a588d612922f6c3270c3d17ae04c8a028b9f11a40334593860e04e22c6c099026d06662898198877f01840cb42bd89da05da10dc0a704360af41df41c589d207142ae42f585ea0d722bfc57f0435161e16b867b04e515fe32d866a8afb05fc10c456985320cda297c2f914dd149e0c582248a2f098419b451589e213b4309451181322822286c54108ca162a12ac3070c2107be16a81ef04a914261c783a689f70f5c213840887d313a41f444f9832629f219ac54f0a8e135217bc31d05ee0cd2279c093011a00920eac16903a912c6360838d07d60d2c1d7443988721c3a146c191051912ae04d80c8879b0c0c1e644a38626120c07985d1029609d424cc67d0cad121e2878198880315cc193822500c208a21efc3030801035e1ef80d68823069c4e844038912128a200c46b04fd0ffe24280a702950f3e04b8a02879b025c09a43cb871e0efa1ddc05701750ed62a986108763155404d820486e709842e34371944e0efa1b3c2fb06b90d96072813886bb0c6419a434f81de09d2196c31d141d0c6e2848198857b19b4358417589e205d214ac23b08ad09fe04b813a84fb0c5c15e89ee84e300fc0b9425189ce05d20cdc17502e612dc005819a847b11ac09d421780be27d2108c501030907ee0678202839f060c172407980c201e20e6c29f04e9071e01d80c8800f018400341c5899217220e1c5a9040506be01f84f104c605e20c4c4f30086081a0c1c53903d905061c8853a827f29840c241338a2a066a08bc4e702ed0456279817882270bdc19982e10409044601b8172815f0bfc056c475027102ae1d88451076901e6110805d8a1e2882016c0cd005a29ea003c2210c2d001633280308007000c00288cd000e237408988ce800f001c001838111be017446a811f0bca239202ec003070217f446f400580060004003805d11b201e405588dd0702237c0e388e500b617b446a827f14560012055c1c711ca233c05588df026617bc46a40ab838e23941ff849909fa016c055850f0be609fc09288d48157238c0e2857f0c8a0d8a03cc003119e017446c8007000206840e781cb11be235446984f70b260cb435086eb0cde08f410483750bda2392026c1fb0a6a01fa025c5930afe263a019c1eb09a9000e003800100f2044408f8003129e00cc1c085e7128900ce1dc804f023e253c27e83670d2e1b144a3804d0bc225144a6837d127e136c49d8647092610fc1f283f706a200cc4784003800e044408f81cb00f2013c00083b900b6000c1c085090266066c104811500961a641b383650b9e1a4c20089c68097016c0e5850903360824099864b09b204fc057849904a20f42001c001000e044408f81cb00f2013c1dc805b01560df408b850f06ba17cc104827f022a000c1b3836509ee173c4e54003809e0ee434b86990d8a192c02580ad123a2454001864709b61b8c1a841178002013c1dc8117132627341b882130d32192c0c1804b1245045e02783b909fa0d9c34c864b03061a6c0a089111242084c48e84fd06ce1a6408b85930ad1060e13f84b1032d02ae000811100f2013c1dc8007015626fc4c484f706ce1a64325813f0412084c1ae89c2827f012c057891b027e09fc08340ab8002001c088811f00f2013c1dc849901561a020a0c14108061eea088c111127a060c1c085ff1289060e49e85fd128d044600080790772001c02d807702220e04284837f033617cc104831f035e071c34d81830b2e06244d4898912362704025839b0b1a073435983cc8313013c1dc84990bfe26044ca899f0cc60e6c1e74183841200041dc822905ba0ccc0c1899b1312246c19681410f5d060e1dc84990312060c27186990c9a149a0d7c07900ee04441c0837f0002013c1dc81af0b2e070c4d489c71312270427e839b0b1a19041b341c38b2e12642ff89a3130226544cf8a9b073616343698698835f001c03c807702220e0402d85090336))) (q (q (ReplayFast.packedGroup 6 0x461a1850f0e8612f40088349089a0d1439481790002059c00f873289a7134c0a4456d8aa2095228bc0db127d134e329849e86870d0c269450f8c4a1dba269c32d0a1e1d421dac0970189041618285530c19007e18283b4803300643a3801f0ec60ab42bf878d04aa154c00884bd02f61ce41a2872d0596008e0b382371301007e093857e803315fc2fa847700321d8c28b8694803315fc2e18781086a0044011801f00320d0c3b9834909a6228c24687210f0e10fc08280ed111a15b22bfc32d0cb90d1e053857e86870d1c1a1847501320eba2b6c48d0ef615b43c3478d899612f43c68255079e251a3c6c7930f1914261e285089293026434949478bd615724a2c0b90d55250e2b982288adb121409783d70ada247a4a0c55304a91e4e311879292730c1c09e48c1891a10fa32ec65d0f25163623a858c8eab090414f85d104e9049e17d81268cbb189c3b1434988ee0d220d8c1b11271192631587688a1f0f0c3aa415d88d6057226ec48d08ad13061928152868b0d141a1864889130ca41b6415d89120d2209fc4b709821572036c2f906b9011e0d68047027e01b2027c04f07721972004c15d00110f9e26e83e707360d320f8c1f11181140e281850f03b1085618782e904820cc410a8686927f03ac522829d117d24f604c80aa80db011c0d6806c927324f44a981a7114d248e0b382b113012486193861a828315240a04371814e0dc2451c307114522c624188b0923f055c48f48db8626236a33ac1eb0ce900b602f802c923f0c3c33543ad84d20a4201ec3ad0079184e18086128403057c100491d88ee184a0c4c189070d1b2617182470d911a4e17f869292371bb409c420182c6080248cc45d08b6211a48bc4e9151a157a48ac45f08b6217a42dc5d1126d1cee18086090c25070e28983750385025604a80248e631cc4117873a8dab01dc063403d89d600f212fc653028d096612f82588a37091c36a44f589ea146a215c42b0862216a487c45f08ba213a483c9f11489230e17f86db93fe1b6c1724559813215620fac8c303ea262247ec2ff09921a6c359426984d216942e2c4f10b891a9e00986a691f711c413f4215862a04bc10a48db890603cc0a548cd865223321f4c5f507d20952412c46f1486183a373c42f01da22fc335421593e213840138143042a09ca24cc8db0dcd080e10184988dfb11dc37e470f86261c3a1cbc825072e20aa412c5b510490936276817a839f006c12681ce91f30ca418389ff11450a0e14182c4919b27fc46645fb931217ec4c54275862609d247ac1670fad06be09e81af03fd20962d988248417082c13943ef81b60fba387c6570cfa1c3a479c1e105de0b5a40ac2f914e91c3e120829d0e1d1c0e25b84ed00b516de2228a448b53003400d80e6899f164c32080e6893316a434043978b6e21fa0c1c397030620721cbc2af053e20d2101c4cf0046080a115c305072d087e2a8860a80130cf4004403783ae00dc0ed421186461c0a0c1c2a5102903fe19080fe801301540048210822b087c0c14037806e08aa021c043022909d6079848304ea12640a348f186021be2340c5750d01239629281dc91c710d449448df8556237a470c177006e099246fc2b910692376185833091b703bc07587c091b3132426085de8bdb17b430d848d11af144c2ef48d58a26076a27cc19309f2017c113417784ca13c40bb418f831e089a07dc0fb01ea00922f9c5f300ca088a2f9c2290446143c2f946a58df61a92468c46d1451233e18e836c8307020c0c1487b886a21ea451c47704aa228c2988a4c919b11cc51c85491145027e23a82ff013d0d3e2e8834e82d70bfc070816a9197222416b48bf8cae193c094477781b20fba3b9c7730eee0092278c26509e209a2352c6a510d10a36190828c8c0b091c30247d981b2164a372c48308521f62133c26709da1b9202dc1d703ba016c51048b78a4a076a0aac05f020503fe24780ff02a922c62e883d7084e03cc20441bf837e2742457c49106911f6e2e883d70cdb120c33644118b2609842fa41c18382262c20888b683831f6c0da81c112dd229602b805b0445228e5538a4d0922142c37e489785720aec3eb47db915606a445847d987ae19b23ddc48d0bd91e260a8805f02a5027617e80e1013a04d2388c05902050aa60bf82a9139d06f617181fe83631c440de81b112711c4645281a51145017602d805c851b03ec146470f81d609d2349c4710d251c2607e814e80c3124419480608deb1bd442047038bba1882380c57714691bfe2aa80508df7189c37d46fd86920ce20b5c16b04c91bee31688868df3154451c46f58fc205fc40746f382ca1b6a0cac19514011bc60f382e4808b0ca405180448ddf09244fb409f81c2027a2e2c5c504d11bb606e80e1004916462428a4484b70bf4171825b03fd01862c8806100890a860bf82a1139d1bae17182dd00651b9e41d80ed0f5516b612585ac8dcb099c134803f02ed1b8e39a873909a91b863c4878d09a91b6e12480248aff052418a857e8cf3176c33c46c9844a1b2411446d985fe091c36b44b3870e12cc1c446d7864e176c2eb803393fe00cc17246d3861e0c2c3d546b5861a1ad2364c0610be51afe2b98a4c8d7314942d046b782d2076235ac30b0ff91ace12582e48d6312ec25b85de82e305c4028420793e60cc201ec03d040d) (ReplayFast.packedGroup 6 0x164c06c85f50b5e0fc2220c4410ed9131617b871287230e44010441b86820cf420d43fb89060fcc51d891e86b30d641fd441b88361b1c20344a1890604bc1a0833f08521b6c25044bf8f0603943a444a18d8e0fca220c5eb0e9d0fce1a0833d01da101a1f8c3f108820fca20dc33f0682106a215c1bb0da2021a212c48b081f03ec0a840d181a2115a1dcc5610f750bee05c8226802f005c17d4305802e0c120a0c0170281004600b80108073005c01c43a1802e1c5a1cfc0170cb90d2600b8532868b005c32441bb802e06ea04ac01701290ce600b8616866b005c30442bb802e143a132c01709e5097600b86fc81f7005c07d4201802e13520dcc0170989069600b84a082c7005c19a4161802e10920afc0170855049600b840e8247005c1d0411d802e0e7a08dc0170691040e00b8344805b005c01640d5802e0ce2012c01704c9008600b80d4803b009400bc3b90372047400b811b0042040c00e82bb0342058c3af84370e5a276a081c11b094d00860dc82010236129c2a9401783720c1c00e81a10c5e0adc0dc811b0402047426684c7097e005c01084d104ba048c39986e302be187c16181030249057e0dc811b003a068412e82010aa60adc08e81630b861ca421a89db0a360b2208dc1b9023a007408d8381034205840af81a50592058c39082ca8237007408e81b90342058c15d811b0e5b0b2c16487218602146a2a9c11d003a048c2a9862f0e61191e2928646803b00740dcc0670371129624584a4803b0074194872c8aa71cd43af41b9823a06e200ec72100ee005c00e80c70772048c05d43b9823a0ee2033c46b00cd0ee61dc85528e5318bc3be472780ee0322390c721023a1c9a390c7290b9e1c82394c11d0e511cae16589de8e070bfc2ac46ff82ae291230fc32313fd186617e851a8373187c397875e823705840af81ad0372046a0ccc48703321862376c59f0a6216820b7c16f0afd1b96264855c889711941c7844a8d930c1c48e45d389ca138c305400f829e053422685d28017003c00581088087010c05541b7849e06da265c3130dc90eae19386ec84070b842654081875602020b2c165040506be18181ae8bdb0c9c2f6461785fe185a16fc2df0d9119c62718702869f0aac1a74141891a28d40a0865c860b123432e861c85f7123417d831d0ce228fa008ca9700221aaa100c30504011b8604d86fe8c470c9c17245538aa61cac311876a8aa71cac3b241b982c2057c0d681a3037222ca1dcc3b90aa61d9418e83b90aa628343b245538c560ee42e781270ebd0ee626684c7097e1344316862f0b9e1b82100c5530401048e0b08163064e048a027c3b9009d1bae15f86ea8e7708c419846e581e61b9239ac73504621cfa10fc473043d1ce621786448e57189c39541d3870a074c1c14733865227fa397c62f0c4e1e3a38ec3310c5e1ad20d3c477127104963a5871d0e7e03ac1188924823b0c7408e41238ae6089208ec2f913fd046e45a81a7139d042e085811d0246049444f410b821622ec08d88a08217042c08c89008c8b120c07686448e5b0c1c4ff472b8c5a1e52394c72f0c4e1c9a390c62f0e55187e31786250ed5073612081cc8a77150c390861f089a114c30882dd0a751c8616c82e10c22114429d4717898a28c2379c5d90c991bb62b986208dd7062c1474223845210c411146e5884e1f6a36dc60308c6106a0a0c1eb02811b6619280b902991b5e06681388ca7194c344c83f065a18bc41b4653865a194c41b468189ca282a33cc411066d19c6299861c802302c4008465d8bb2175406a41b783c6285c11189fd036e07fa329c5cf0c4e210a326c48d0c3119262458a8100220542322c157061e22fc0a3437186e2052231fc0ed0dc900e603e8039002118f60a985d385b204ea299c50b0c2214c4132425f8596255a10bc47f04be127a0c2c50b0d1e1a2c4aa81850992174a040c533010208ea008c011042d185e008891a8c13004439d457f80221bca2bcc0110db5153600888c28a1f004441244f380221bb207dc01101f5135600886808067004401944cb80221baa262c0110cf1130600886d6897b004436c44a1802219c2218c0110c990cd60088334884b0044212442b802218fa207c0110c2d0e86008854c873f00443044349802228621a2c01109e500b6008802c8687004453643398022290a132c0110671035600884d4804b0044012404f8c8a013a02cc03500b20334084840f01cd011e4798688805300a402340d181a2035416c8138837f0b8c16e8264812b0044047809483770044048863c82f310ac0bc41b7802213b432641ab801e12820d4c1a90356231c1cd88c483570e7c1d089e8835327b4464839d13d505e642e842910c10576247835c8033170c21f40118686057400c801102f106960d581a5036e06ec0d189d4834b06a40d281be86870d0c218834900320c741a2434386920d0a218c349002200621a4ca410692057400c41ad92e226040d688ac8353273c0d489dc840f081c48f434980220d221aec0b909810d260ae834906b90fde2fa83f70b250d760bc801886930be426584c506ba15e2199c2f906650d1631786250ed228343cb43438c5600620bcc62f0c9105de1238176803f0c9c4a140118c5e0cb40088717115e11dc28740118a1e00441a184930b861d6400f88c10691007e218815912d5)) (q (ReplayFast.packedGroup 6 0x12841d18406804f02a401383150746143c0bd882f086e03ac21182168a1f009c1d180d1080d0cee21b833a880f10dc22e80a9062a11fc10b849f01d61b744f88406804f03443d683a301521e9c188845d086e18ac15587b70bea09544a084e90f36117c0f080ff0b7a127c3d182c50dba0904177889b113a009a281c0970d2513ce522882e88470fec48c44078f4e052441840ff88fa11fc3d740d18c5e034422d80d1094203441d1890f08fa10dc24f86dd0d5203fc0078406842318943f540ff891e084407f8561084513be312885e89db079c18244e18c562012267c3010b82183220bc16d04d505460af8150874718bc20b400f891e0e8c007809101160ccc0af814e801f123c1d180e1001e057c19981528847028c1e544178152105a20cc3dd099d105e270815908de123c1948a4d154e1aac54c8789010a105c05880f70832057c22b81bb08e210dc07084050b8e108a070c2ff01c204d2270c15901a211dc50182550bea123427480810b4e117c152c62b0f6d0346247825508ee280c320808101a20a921f1c1590f5905ee315884c82a7054c17083e30c7900ee0bd803f0076069a26ac26509e1066624680a9033113463128878899b155435c43cb88fa0f2a263c52100411316312862b102112fe17c882c883f01e40ed437586ea107a25dc205095a156a25ac1d90a062882256c20509da07fa250c625109d11be31287b888bf03f41cf80210ade193222dc62510b11166312880688ab189441044518c5e18ac312886a888312342f743f981fa0fe408e442b82be2a6219ac47306690806100814081cb1234072442583c6188a211c101058a279220dc2c50202258a203c101058a2582042c537010a08ea080c2b90556101a07cc10101f20072203c2b51025101654288210b66206a1fbc3290a8e153c18243f3848e0a5a1f1c451010d0a5600d83e305290b7e00680e7034d09a616f826884e705fc13943858c4a18ac3e341fb86d60e12067c0cf03f61b2425d86e487db06e416843e1886e21ea1e0c5f5038a09521acc31f0a4d0a2614485ab11ad0d561aa80aa802f005c25a4357886e10fc4ad433d8c4a18ac442433b81d6085a03ec321084a01f4540420b8caa195c16b867d04150cbe11a89ce85f31c3c522429385960a4a06ac46f01aa182a0e6c2d10ae6176c2eb81250b39067619185d70c41051e1f085ac81fb15ac29d40e58bba0eaa00bc32f00ce051c00b84350efd005e1978067028e005c2178784802f02a4033832f01fa1c7c0978147091a11c41ee845708461d3418980eb0556067417c8017063a1e44301852f01b203943a282410b6a0bc412b867309c2009c0e681df0b9a0b9422a841d06d6287a0cec32f00ce1d840ce86270b261e420cec067065e03f438f876102ae1d3415580eb028e123423883dd08ae108c19d833d01ca0b140ce811b06d6257a0cec48d00260e5450e8a87124e0d5c1cf40fd891a11c41ee845706b203f4006808503390d662468a4e86830c0c04b813c867f06ec501432f886e051a07ec47101fa057c08d835880230ca4008419d891e0f74238814f0c7a06740af42a5891e0ccc0a783f30c79051e0a3806707820cbc3c887850942019c23b80170ec2055c0338477002e1d84152862d0f150a960338477002e1d84246830706760d0437c894107f617bc19f87370bea02a43bf874105d616bc3a6823107d60a94361863b0e390cbe1f683c10c5e0fdc2028471002e0fec19743f78c5e0f041fb8405865a1db21fbc3ed091a18bc19d834108ee17d400b88f90b5e0cbc3ab87150bde116c1f5873d07ee1af44f881490ea50fee12a85f50a8603541fcc56f0de50fde0ac88f90e290fce045815e87db051c196862f0eb50f063128067065a13321d1c3e301ee0374348433f80ce0cfc3bf84610ee9003e199800e867f116c22e8770866702d4058801c865f18bc3158766829b0b4c1908471029a054c07a8453037610ac1d242d3816a17f20a3c14701da0fb4196862f01d22a6438a4147865a0cfc1f68147067a0d0423d84070d9618e4169833b0666164c19785f50eae0fdc1fc8968865f0cf41a0847b080e1b3c2b3859301b204a432085f5060e0cec31882ad065e12fc2b684ef12b10cce317847b06760cf43b6860308be0e8c20d42d382b61c5433283c0828f0cf41a0847b080e1b3c2b38581025e0fec0ac814705a6106c22c845d08be05640a3830902b2110434a80d902520a6419943ed80ce101438f83fb065a1d821d2c11b033d0e8e44a889306de224219fc3f300ce0cec19f84ad098e1c7c23d815b08b61c54288871907da13441d283a30112280c392854109891346033871f07861c6a1f6c33b06820cf434f86a30d5e1b041f644c7895a205454c80e9067a0d0455385cd08161b2c31c8a4d0ac210141e0c6ab01460cf419f847b02b60f043a943ed880e04341f644ad87e612b426384d100ce1c7c314832d0e2913463128405949a158455385cd00ce0d0419e833f0ef2120420286cb0c7201141e044cd8c4e1d82263c72500ce1e4440a862f0ed912b6250845b08f60cec1a085f511f216bc1f584af0dbe127c38d83c707861c8c2b687188943019c47c871e87e7019c1a0833f025e0fec24180ed07e6128436386cf0c6e12bc2c084c7028e0b4c256845b08c21d842888774898f019c19d81590f22) (ReplayFast.packedGroup 6 0x15cc16880250a0a167a012c0fd05a217bc2268024829b03a40a4412581fa053445485db02490cce40687f31052011c41f421b9006086c42a42b7846a0adc198431989961d5443e85c310510c3615b87d08613120423342df85ba1b5a169c08907510aee282859882a3123c0a842a584f602dc113421b878a121410d428b92ba100a143c581078d0a162b581b884f70bfc26b80dd04af06ec09d424f9132011a0b4c00f02d1011e186829b0482011c0684233850e1302116c1a50453010420e41a58082009c249832d03da23e40e78107042e10b40d2822900322432114c04103da073c47c8027065a085c0d28193820e064a0e7c2550a96250423b80fd060e0c8c0a683ed039d07b619681ec842f18bc42441ed808218bc25040e381c62a9a08ac11503d9069607780ed0f5103d654c82d30d5603d40dd80e1066506560ad83e2829b03f409484b7029904962eb81b9024a133a0a6c56f0741051618985d10cd9041615682e906610106317804081ff1f6432240e993e60346175830d0e75010602288f901a2010422840d1902a0116020832d008a0564152404580820cb41528041008a0cb412a85f509d20c1c01380e90aba14d4298862b10c60344076842d08fe117424f82170dba108c184831513e228c41728805028a0a1411640e9879e0112042c1ab14f101160208493055608cc1c2862b008a0f0c2684045804e0cf4076842d08ba085c18a806d0989010602088f90082205455385cd149a15842488027008a125424d86ab1532028c04280e9079203ec19d86ad0c6e09ec20483d508ae11c4277404580822054526856108ba10dc1e4847d0786011424f40e38bbe29342b586bf154e0ca42d285ab020a0b940f6869b045101060138493065a038c07f842d034a03f423b82550b860064094854b0ade0e84083814d1116223402081590329010623d845d0f5e1ec43d385d1071e0f5c020827a832b095c0ca824e84af117418982170786132c42841a5865a06940ac846e834b009c07180ff065a06942b982d1085a11ec17f845d08de0f2407683c3093e085c36e831313e2101c0a28319048e12f405181e90b4613e426a41a5804e0694071424f88ba1fec2008830834b069407f41cd84ca04f207fc32d09261ecc07f8107106603ac3128865003210dc42983c3125d038e196845d004e07340718159093a1e8c3d3829d048211bc196894104aa17d42c98a030f3614f42d787af01b20224177838f04ae0f2c1d340e3804e0cb407181cd065a0534083832d0325069619681a4839b0cb41458159049e0734237424f8646093c0ac832d08dd0a2e19680e3085a11ec22e82bb0ae60b440e685cd079211bc1e180ed093e1b744f886af028a103405183bd044e0a2c49842bb86460694127c94101fa0c1c12a854b039f0e842b781cf05760494127818705be07b20d2c42d08ba11641e4841b08dd038e3d9815901fe041c07140ff8f66056407d81cd086e03fa071c83301d6038c485419382020b14484414d81de03b43d340ff81fe11743d9885310020f0c26940fb8c4a219206bc2d3029a02c40d283a502360b6c04881bb01f6035a0b4c303012e05a4070813504fe037422683330325106e0768401862a0f0c10b4277854609da1f6c0fd07da152c30841e78606025c0f342fb91b2248213cc491075615cc05c82fb051609e2114c6a704f1045608a81be83cf2a64355800b005a04d20eac3110451007e19386ef03c60bf400f84010166040c3258578837f236434b419183ce06e20b4c0970606027409a82d301ba0d0c302406f812e0afc0b489fb037e0794132806f0322075219cc44d06710c7e30a843284e7173412e4229854e09ca0c9c14f0cc202fa0bdc5f30db1038e1e18852810318bc0bd40278102123c1ae802681bf038c06f8192831b02dc20d411d860e0c9c2468a350452089c31a85d50bb20b8c0f5818d023a00820c7c571031d0c6618f8a648103009c2498319091a0c9c22087bb0c3a0aac2ba857701010f2e2b28676832b15c41e54163863e0c0c0f1809713fa12b4127816302c20652225c0e301bf037c20bc0b3016e007208ec265023a105a0dbc31f0606078c04b81b6886711dc12a813f0251064e18f82270c6a064c08d441b8326089a1fcc62f0f6d0d9e0ac847f07f10c66013831908820d9c1c24319804e110420d831888471b744f88a450ca5106e1b380268633056418c848d015218742e682f50835009e1968026846705641c2421b8466078418a838f0ac6086a20ec6250c5621c220dc47f0c4a18ac25f884287f310cc28b41718a9e05c21bac37508390f2e28e859e808b1b74354804506750f26317845a878f180c225433b87860f2a155c4510d49097618f86ea842b0a6c10a4081860e0972013c62f004e020425083c308b504a6180811d0c1d0206013848d02520aac23b8a030bea09542a5845f0102169a155c15911f21eb41e487b68253009c47c833b015203fc1e387ad105e13cc21b80eb0556195c327812908360fe4423441b81b60e8c40b43c781fe02a41e187af086e20c452280eb0556195c3278129078e21441fcc5c30876106a1e3c0db10320e8e1fc85f48677009c068c0d1109a0f0c42b40d1878e0f2442240278c5e009c06883a30ffe1e7c22e80a90ff60c4c19d40278c5e009a203c6251071009e01380d108de)))) (q (q (q (ReplayFast.packedGroup 6 0x132059c07103f5025604a822d012a094c02683010166091c193831e816702540138253009a10cc1f482fa812b0254129804d092610dc17a82ab022a0c042e18a3908e605942a48129028215dc21f835712da0e842c28107121a03b4075883c811f07a40598393011e021a0b3c0b70445059625b84b902c9056e192817a828f078c17e864a812b094c4a2804c806f00dc04a804c8287099409a413d850e033a079c0f310b502862d986b1141624d204ac8cf02b6056438180410f590136467804d008a025401b862f06ca06940508143034a189423a88f1062a217c31f85cd05fe132c2f484070dce146c51880d9030e04f20a1c143034901362288301008a00dc23b81150bea09542e085bd02ce0c8c28d804d0a6a069c1d08261028d059e1fe84930b8610fc21b810701da2432040c0410101045631583f8808b233c31781150e0600dc0224115822a1c0c10b4161883e167a0a2c1e1045e15f20a1c8f1024f18bc237411d818a0eec06441158e06009a07fc0f30289025619680950c5e1fda04ac32d012a18bc2704095812a23c4074c62f08b1025631780410ffd00de19680950c5e03a43178095006e010440b4037812a18bc01b845481df010c37081d1095503a6315881e81a71a6c12c409582d2025447c86ab01620ca4248878901a502562448027012a124c0744095865212443c48a9901ee025435580b102a22a9c2ec85d502460d52074c2010555016e04c858d002200d601a80c8806f2a9c239821f00b615442d280370b91034e07a826509220ca43c48a99001615fc35582ff06ca23f406985c481c704bc075820b0286083c10685868087026c2aa80430dc1034e069811505c9030618780c081ab026406240758bb6175c0918074819f0c541ff40cd82ae0cc2060c157040d028e190840e80eb02ac1d9835b0721017e02f8a2d0cbd0036006865a80e301d4038801c80670efc35080c0804b078c04b84770bea27ec0d7402385c213b200cc3cf004619e400c87e9004600cc09283a3004a170c3f387f10f3a1fbc0ab84ca8033049c00c4065809a1a6c0624025824a009200cc023003200cc0678025860229341d1856f01c5006600c80cf106a1ed4011830100660e8c2e1886110ba092c0518855014e200c1688573004a144c1134019819e0064011803300ca055c19e87a080cb11dc011803300ca17d42e085bd02c217b415240658f421ff41d185c31016132c404401991be008c01985c30bea17042de845f00321264083806502ae104447187be80cb1b4c068868713e21abc07f87ab0f7a1efc3e084810ba213ea02dc55101fa1be406a82d90ade0aec30d4047816618d201dc4730aa21be416c8305006f174c2d04023824e008c01b88f9019e1fa4019879d02ae016a01bc023019e00cc47c87e70fca1fa43ce812f02ae1d5402383fb0fda1fbc21a8516804723e40118593019e0b1446f803b006600dc08e80e901de055c41a87d701d6059c4898a1d019a1c4403281ac81d30c1c50182c501d1047640e81570f4903a60128385017a063a01bc023019e0b1446f803b006e03bc0ab811d1039008e067803311f2016c07480cf058a237c01d819301de04bc011811d90061f5c117892281df03bc3da4023804604fc08e824f0fa9064e07480cf103a1f443fc87a50d6a0bac15b868713e2052441140e9819e00cc47c803700b7110424c8192806f00cc06782c500b617d412a85bf0b76150c010851f01d200dc02e859e80b700cc01d80cf058a17d4261852500b504fe11b82310f9504763fc80230f9503be3cc80230f49033e0e78033819e00cc0938866819f049c47c80330fd20c1c2ac884b0a7e280c0448477027e086c067836504f6217405b846101de21541e2850909fe1bdc08e87d7047214641dc8594823b0fa408e40ef90ba10d43da883501d62184083843f0ba224dc49986b111b21572067c13f00660c1c2ac821b064e20d4501808b0b2611dc3da87e9038a033c30a82e503be03bc430848d04760a5420c84dc81df0c4c097848301dd086e01987e9060e1564425821b0f6903be177824101dd08961ee84dc827f00cc3da83070ab20894191813f048e0c7a09fc033060e15643da813f044b0c1c2ac884b04361fa2077c5d101de10bc1a7867b0cfe0b5c36684490811080e21783e0838b0cb440e413f81520c8c18383e904aa17d4490813f09d207142dd84c104060a2411240338c5a00cc2f5886c84030c04466404786560b1446f8047104d051e18083490c2210c41474141828215242ab8201073e16f40a3414188e6184c33a83350b8215dc0a0430d8906121443942af855e0c32171c2b90e7105962ab833481ff19ac19940e9858a00ec0ee4033806618b447c87c280670cac1cc80e911be00cc0ab862d0fe620fc4148875090a1bfc4f8868706320344440880d0f7615d421940e980660c3c1cc8157015218b441488810602170c43e863f0b9a146c2198539146100ce07f82530732055c07483270c5a194c18c830704aa17d41e08881027e13a42dd87bb02ca00ca074c2ad04a618b40ab87f3101a03a417143339076164443942e382ae04bc32985b70665011e405883b0fe2041c24c8889008d03fe15680a90c5a220421780fe80770c1c23b85150075092e4588a3b11b5088e171824b04450e1616880250a0a235219ec3010677) (ReplayFast.packedGroup 6 0x2294063400b82d20bfc0078a99065201144a2800b0d4e15340a1807f0a7206fa014c2ed05e60692004c01900520024089803f005600dc036807380ee1c9c29280c70b3e168405c80b503fa12d2036c0770a4a031c2cf86ed02c202e403c832901a500de0fd81e9038a0a8c0bd803706ca05a40f981a7085208dc164843f13b500de0e282c1006e011605a86aa806f05ec0fd803704220d7436c80b902b6113416f8108806f082411a8197054100ae0fd8029038a0a8c0048113001e0574108802b006e05ec111819705820cba01bc03701621c9c048842a806f00ac247814f01ee06ec0a980bf00e6057a015c48f016a1c22014c009003220540894009865a00fc01b801903f603ac07e815705460c2c0368209003e17bc22082d1008a069c23c81e90b9a059411b8a45085e1b9c07f82750cb2195c22383d905aa193c33e8637025a09dc206802b06c2002401480a500f501b600c80fd02ae07ec151821100da1a1c06881a7012e1a4c0b881f3099607a4011816513f605ec11a80cc80db055c00c89f1049500de00c80fd02ae07ec151830b007e06b412082e9058a1d540f48441042200dc44780e2807f00fc0e38195036a1a240e181d101d60c4c097808d02060904301815900da04dc4798655019d071e17b808c8387205404641038206233c04641b5838606d418b8a0e832301cc0e341498096262a082c5c7045101160ab830f0bde1104168844d03d21734060863f059a0bac0f98275034e01140fd40cd82ae0c3c10880a70292053432c89f1034e19a43438105019a06b416782e7068e08642b08223012e28c428d81710321081e1ce80310d0a081a0eec1d903ba0a04331422b8a3e131a114c23913bd004600883cc844f205400c857b0555087e19181b907e60a4a10ac26b048e0b22106c2c90c320b2a0ebc22902660c540ef408d80320aaa043c1e5011a021c1ca84ba8387006410f403f80320832008c03f002101061b68040837b00640d3418b8852062a01bc0eb02ae00dc10a8687088a241a0c5c2ad01b61912092c019055608b411582b9056a06bc09282990bd217fc054805b03da12040c581df01da06f409980cf0cae18dc27d840d03ea0d7c03b85250dda11a428685a1070e0d4c2af41bd831602a419182470ae606f4337418b84f2062a0dec52703560b74016418b954e29341428491048e0a34290816d0386075a016c2470ae6062c337825d01ca08cc113802d09e105be0d386270349034e35b80d303b1024e17e82e50af205bc04981bc82ff04cc0bf81fe837b0b6c0de424b8292059209fc1330292016a009c013027d00660098018809f004c027423b8026126211cc013072d060e0098182845b004c46f422b8026225a114c0130da5088e00986f4843f004c37d421b80261f8a10bc0130f410846009880e841b004c443420b802621ba103c01307a5080600983d083ff004c41a41fb802621020fac01310b907ce009887e83e3004c43941ed802621820f4c0131105077e00987b483a3004c3e141cf80261d720e2c01310d106de009884a836b004c43341af802620720d6c0131055069e00987f4834b004c3f4419580261fca0c9c0130fbd063e00987c8830f004c3eb417b80261f820b3c0130fb90596009887682b3004c43a413d8026202a09bc013101904ce0098802824f004c3de411380261f12081c01310520cb440f85cf0c4e20b2026c5dd009904062ec870081fb004c033886880c7018c35d40fb8026173c00c40f980261fa447a881c81df004c157881d05661f5a074c3030686040c0ff40818026189c3da405b80262152026c0f9084101161a0844b036d01061638336807704bc09e403785360ba446e40278b9609c409b4013865a009c00984930bd60aaa013c081002718bc01b8013006e00ec2b680268077010401b80fb0152101c22080e9091a00ec02d812708fe0d9c17c84ef0b9a2344326861d07920e342b082d902ca02b424b80d9127d004e02280fd009a0e8c24685f504aa15b41fd8012809b00dc0778026808b013407d8441008900ee02080ef020203f401d41018082016c0ac812681df00dc2b680fa808300dc013c02700822122026c62f08a900de19680370bd60204196803711f215b40774037806e013401b8228809b14442284037809a0cb40f6809900b603a401b81670c5e049c18a81590cd6195425780ed07fa115410881e105de044c525845302020c8c03a861c82031154093812f020e101c08082c50482232a089c455080a24541f784ee809b01342f5811300da0202089c30706750136317806d08a22514036847b05a215cc2f785cd089a114c093815901de013404c8455075e167417c84eb0a8a0e8420340ef808206540d2401389d211dc2e485a70476004c00d833e81ab026409980d48137026c2aa80ef0225059e2668042819b0c3c0664165890a0dc20a2c3110289051e0498146828311fc186403784a600da022c253008901061cc804082530c44105412383ea07cc0f8411584820a7c25140b786460a5a057c5db024502564e988b9036a278a026c115012a0bf4129804d03c6124c057822b07620aaa057c1a50101007619386ef05fa109417e81e30136023c0a38205095a059c00e4095812a069423a809504a6013405785730bde114c047809904ca0ebc2cf80b706fe030a08ac25305ea)) (q (ReplayFast.packedGroup 6 0xbfc2ac81b703ea16cc0d284030e16193c21a81df024a00d409a80c9018a036406e806b00e204ac04180eb0a3607fa01ac00f004e189c17f8559036e07d423285b3086a06942a084030e161b04386852900460d2c33380290112022c0228187006a07dc06e8265026601c42fb4045801612342928077070e031c1b58413075602ea01ac00f004e189c17f8559036e07d42d981a508061c3433385410052181c246818703ee04cc2b983ab01ca0294164826880470fc41f580d9088e0b4c09a401f8c4e1104007802705fe002c0ef81f50266118c2d98035012e05c409f80230a7a007a011c6570cfa1954383858b059a02a401181ff13f603ac0ea8186806b009c0fa800f0882002c0ef8035034a00a421a85b308c604fc32a87070b16100c29e81b70b42027c04c8525022e048a01ac027034a00a422081f50b66118c00581df027e1954383858b080614f40db85a106f624f2013c8cf001f0cb4007401f80460812007c48d0bde002c30382390b8e049405482c513be003c476801f041e084c4eb89e700ba121c02980c30096149404c8188801f003400a80e702aa240c495810d12cd002e54c8aa7003220540078125001610fc10182390b8e0a0c4f2400f800629342b5894506521804182800f0a460b14028401b80d20dd2001c00b0005004617482f10389000e0088045102a009c00d80970b9602444a28815006a01f403582c10006255a013c011012e019c4a28013004d00d604b85cb0122251440a846b00fa015416088a70007038c04980028023011440a8945006a004407780270026097a01ac63308d6122c31e80b1047a0b6401a834480ab02f4541868300b204e2022c4a500fe0bfc40a82cb00fe0bfc40a80ef0d5602c4022806300aa25140098019011a046c1d288ff017a046445a408d85fe2054077810480ff018c02a894500262054022807f0016006407782390b8e1caa03fc47114e6095a031c055004f205400c894501fa009c005c0f50015009e0c381a5026608bc0d780f90002094401381750222066c23880950b7207d202ac3df002323ec1e6827f044e025c226803f02d216a400880350145013e16e82d903b209640ed404b80ee2392024c215059500f615c80d28073004c09981a5045e061a01bc01f042100ae38586c10ae6180c2d983d7084e00ac1f5844d06960eac0ce80af015500c61ac81eb0456167a017c08f0b1a035408d401b81de097a003c0fb036d0016264807f0d65000e00187d3053a1f3a001c2b1006d000601c800106fe001a000c00300020de42fd4001930a00bc00d8001000a263c1db83630d3213642c18201000100160018989000a074c0d94005930a000c1c1802f1306006c00089890b2e263400289910bf2178c1f3898113261a3c08f895514ce25ba002c9830002000c1c18597131a0e6c26f8985005e006c4c484e5094e17fc2f389811326047c002896f07ca01542f8834c805f000c4c484fd0a02264c4b7811f0365006e001842f1311001e00185fa800b006450540038072001c21e80010206262c1be83770006260c4c284f7003600bc002808c805f0004081858f1315006e081898b000e10f4001837d1306000405e88bd0a32081a003c03d130600c44c28377115600bc081898b09b6001c37486c506a20f941bb88ab021e244420a843e800f006c0038031130a040c4c5803d1306136c00081271326104c031804b09ea263a00dc031130a0ddc0634007806226141bb8103131606840e080c70002001c025801a806300f44c1800102060d7c1c38049000600c4027808d817a22f2027c1031316081c0818519131500c6000803d1306040c1af83870092000c03b898b09ee064c02788bd00620014347857b01721a2c003896f019606142e88992809f012401e810306be0e1c05e8002809300f4081835f070e01dc01e810306be0e1c4c1800113160124469808d009d01261fe8103131613dc05e88bd00621a34347805512aa25bc1b18007076e263a01ec37d115604241be88ab06de26140248103131613dc09083fd08760da434e852b0a5a04b401e80f103b2088403c81dd057e264c2f089910032171a078c8ab0092040c003896f0382059c065826d058e00640bd85b31322098407888f6807b0004469804f0186162401e898c825b0df4455836f130a0124081898b09ee0ff41b4869909b20004025898f076e0802090c37d115610fc1fa812111ed043e087893a824f040c2f2898a8207040c1c088aa8243046449d41099302048449d410380d600e649d88ab018e032408c810f11ee00e448840fb8c4e019c07d820a816f0c8c05b829103960b2a080c0ed007503fe08381ab14f605da060c1f10182049a07bc217018204f2071c1b106360722069c2eb0181034631380cd834a04cc0fa81df00b607b42d98463025e0c540a080a701da0f5c0a580250caa06dc2578777015902fe4e289d90346278205cc64302910136246804c8077121401d40b580ee22da052c48d0201024e15682a30f99004e009821b046a063a00dc59f007d005600d8015017502362bd808780320cb4155407b881a110c205406d85fe0732028c6710b41004604b81e707ee00440284037854e204a015c3d70e0a1c2c2588308804b180c1c784390805007e1968627026500760a383270dde105c0f18025003a0bf400f80870126) (ReplayFast.packedGroup 5 0x3c0ff400182e603e400040038d5602c4194800b128a01840018227007e00140a881910c8d00160058329128a0184113803f00062a9c52688d90a161ac4010852500ee1c9c03986b7009e0012009c1ef03f1003e07581de8017035c0e18007804a005400f801d000e006c303800f001609f417f801301a215cc2cd818d05fe091c19186150ae6011c15f827d04ca008c19c83aa804706e434084e70091004e007801d04fa080c21f812505fe091c19180070036181c00589db0046004c2b9804709f203fc13283ac8027004c0664023801e10fc03b8525016a12a41c4401f803a001c00f8027048e008c16e8535005605ac01680648057002c007801b004e007413e800700460b741238323003e181c1338627122e033404c84750ae6011c27c806c804f007c007800b0476041c21f8203125215a4092401f803e0096467801c803f14f400f8015000e006c014800f0016189c0ef81f503da069402d812f0282118c1eb85b3004a162c0db80990055007e003801b00520a6400e800f0016007c00a82bf00460bfc21f8203019a1a6c00988e9018203dc0538080802b003c005843f0406005200fc01d0a6a008c00f82c880470bfc28d401f801e080c21f801d00160afc00ac23b020e0054486401d80360cb4007800b0c0e08e42e3843f0406189c0ef81f503da06bc07680db126a021448240158036181c007800b0476041c21f82030102055c0ff81f503da0284079400785ee003c101843f0016001c083823b024a24a416480970e4d001e00a801d0036003c005832d0606058c05681df03ea07b402d8133000e0f5c0804015801e10fc00e801b0c0e002c1968163002a077c0fa8179024a016c09980a70b6623bc1b988ea803b189c00d401582c6017c0b18015001a025c181832301ce096c30c806f02e21bc40f28651043d006e00c857b0012006c005800f003a07a40f98113061e055c171863f01b2173445483408037006c00ec019065a071200dc00f003207a40f9800b022606f400d830f0af600241188237042205ec0ab818b0c7e09cc0d6401b807a06f2007c57b001e02a4004400f8016003c01382ff024a189c0fa85b30036007404b809d026a037439383b50192061c08e805703ca03a428d820d04c605fc01989d68037009c007801f0c4e07d421a85b305fe15640db84650c0e12340d2854108061c2c38686c10a52008c1a580350036022c048804509ae113c026804b0492014403b82c911c10146085838b0a4a0b22025c08b016606ea022c0dd0166099200dc2ff0ab206dc09d80e1026a06a439380c5089e037448b82bd030e105c00d80be806b002c00780270c4e))) (q (q (ReplayFast.packedGroup 4 0x2c001801903be07fc09981d700b60694014812f03c2029c00280cf0caa196432b82d70cd218dc0a2821d030e05f4137801703da10bc292864700ee01ec2d0816d06be12cc2af4017802a15cc0058133000207fc00181df00b6029c0eb801d034a07842b08005019e1964334821d030204bc2bd80090c0600a432a82d7048609140e7800707ca0ff400b8949036d005e06786550e0e07842a0838f0076100c09883db0b62005a00ec503000d00562cf8525000e23ec00a80010592002c002812503fe001c2ce859f09c6000c00c801d03da041c2e88925125a00e446c802f0abd00760058187000207fc22081990266006e01c82a8802b0c741b683370002167c29282c68027033c0f68129044a249447383930cbd00061968125000e11c4007800b003203f401481a506ca06bc2da8015026615cc06f802f0272067c0db82dd011202442a0840306b21c2c386800101f2141c3338012802b000c005832d03be0c5400c80fd000e0d940d785b5025e180c00781a5015207b402d80ed019e195438388f3080608fc0db80990b1a035403a80c914f602da007c8fb000d002e195857b0006006409280070016189c089800908e202a40b281e905c603641a0816f029a00f410882370ae60b440bd85d70061002e31380030032055c08940058006) (ReplayFast.packedGroup 2 0x42bd80090ae6005c002809b0daa16840018001002e00542b98079001a0934323400588da006401b86030006077c02d8183035e0b1409780a70022090408a80050025006e00b80150ae6000400584870086007400c80370586006c0c3401d863a010200bc8cf003a00542b585730ac215ec00080090c06)) (q (ReplayFast.packedGroup 1 0x15ec00080090c06002c001832d03be07fc0eb81af036e00440b7812f0b6a09040f0828a800b002c0008005065a07fa002c01b0a4a001c00a801b0016) (ReplayFast.packedGroup 0 0xce021c0078005002a15cc00c8017006e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15822 : (runProg 6 (evenMask 217) (s15822,get4 s15822 0) p15822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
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
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h78 h80 h88 h100 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s15822 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5536,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1143 u88 88),Z2198,(R u60 Z3072 60)⟩,⟨⟨(R u65 Z227 65),Z5853,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1395,(R u45 Z2393 45),Z3589⟩,⟨⟨Z558,Z7241,Z558,Z558⟩,(R u93 Z1533 93),(R u49 Z2591 49),Z3866⟩,⟨⟨Z954,(R Z7501 u88 88),Z954,Z954⟩,(R u100 Z1864 100),Z2847,Z4656⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5606,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1193,Z2238,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u78 Z293 78),Z6757,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1418,(R (R Z2483 u80 80) u104 104),Z3672⟩,⟨⟨(R u12 Z582 12),Z7316,(R u12 Z582 12),(R u12 Z582 12)⟩,(R u93 Z1591 93),Z2667,Z4236⟩,⟨⟨Z989,Z7518,Z989,Z989⟩,Z1943,(R (R (R Z2892 u88 88) u104 104) u128 128),Z5230⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5700,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u29 Z1255 29),(R u45 Z2298 45),Z3357⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z6952,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,(R Z1460 u76 76),(R u113 Z2511 113),Z3710⟩,⟨⟨Z729,(R Z7402 u80 80),Z729,Z729⟩,(R u49 (R u1 Z1679 1) 49),Z2754,Z4403⟩,⟨⟨Z1005,Z7547,Z1005,Z1005⟩,Z2003,Z2990,Z5298⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5738,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1349,(R u45 Z2334 45),Z3501⟩,⟨⟨(R u78 Z502 78),Z7090,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u93 Z1490 93),(R u49 Z2530 49),Z3763⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7436 u80 80) u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1782,Z2787,Z4535⟩,⟨⟨(R u29 Z1044 29),(R Z7670 u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2121 109),(R u60 Z3054 60),Z5410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5567,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1148,Z2212,Z3183⟩,⟨⟨Z247,Z6251,Z247,Z247⟩,Z1404,(R u127 (R u109 Z2411 109) 127),Z3615⟩,⟨⟨(R Z562 u76 76),(R Z7296 u80 80),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1553,(R u113 Z2605 113),Z3875⟩,⟨⟨Z962,(R Z7505 u88 88),Z962,Z962⟩,(R (R u100 Z1869 100) u104 104),Z2852,Z4694⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5643,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1198 u88 88),(R u12 Z2246 12),(R u64 Z3280 64)⟩,⟨⟨(R Z321 u8 8),(R Z6787 u80 80),(R Z321 u8 8),(R Z321 u8 8)⟩,(R u60 Z1422 60),(R (R (R Z2487 u80 80) u104 104) u128 128),Z3680⟩,⟨⟨(R u12 Z588 12),Z7346,(R u12 Z588 12),(R u12 Z588 12)⟩,(R u127 (R u93 Z1595 93) 127),(R u49 Z2682 49),Z4272⟩,⟨⟨Z993,Z7524,Z993,Z993⟩,Z1949,(R u113 Z2928 113),Z5249⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5719,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u93 Z1286 93),(R u45 Z2307 45),Z3382⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z7017,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,(R (R Z1464 u76 76) u124 124),(R u113 Z2515 113),Z3719⟩,⟨⟨Z748,(R Z7406 u80 80),Z748,Z748⟩,(R u113 (R u65 Z1705 65) 113),Z2768,Z4455⟩,⟨⟨Z1009,Z7553,Z1009,Z1009⟩,Z2044,(R Z2996 u124 124),Z5322⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5745,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1356,(R u109 Z2358 109),Z3540⟩,⟨⟨Z512,(R Z7111 u88 88),Z512,Z512⟩,(R u29 Z1501 29),(R u113 Z2553 113),Z3794⟩,⟨⟨Z920,(R Z7446 u80 80),Z920,Z920⟩,(R Z1789 u36 36),(R Z2812 u63 63),Z4540⟩,⟨⟨(R u93 Z1082 93),(R Z7741 u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2151,(R u64 (R u60 Z3059 60) 64),Z5459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5582,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1155,Z2222,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z6309 u80 80),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,Z1409,(R u127 (R u109 Z2424 109) 127),Z3633⟩,⟨⟨(R u12 Z571 12),(R Z7308 u88 88),(R u12 Z571 12),(R u12 Z571 12)⟩,(R u29 Z1564 29),(R u113 Z2615 113),Z3881⟩,⟨⟨Z970,(R Z7509 u88 88),Z970,Z970⟩,(R u109 Z1905 109),(R u64 Z2858 64),Z4703⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5655 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1203,(R u60 Z2254 60),(R u64 Z3284 64)⟩,⟨⟨(R u72 Z328 72),(R Z6806 u88 88),(R u72 Z328 72),(R u72 Z328 72)⟩,(R u12 Z1427 12),(R u49 Z2497 49),Z3688⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z7373 u104 104),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z1627,(R u113 Z2708 113),Z4326⟩,⟨⟨Z997,Z7537,Z997,Z997⟩,(R Z1973 u104 104),(R u60 Z2957 60),Z5261⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5725 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1304,(R u109 Z2315 109),Z3439⟩,⟨⟨(R u65 Z441 65),Z7082,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u29 Z1473 29),(R u113 Z2519 113),Z3733⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z7411 u80 80) u88 88),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R Z1736 u36 36),Z2774,Z4520⟩,⟨⟨Z1029,(R Z7572 u88 88),Z1029,Z1029⟩,(R (R Z2055 u8 8) u36 36),(R u60 Z3009 60),Z5347⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),Z5812,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,Z1380,(R u109 (R u78 Z2362 78) 109),Z3550⟩,⟨⟨Z528,(R Z7188 u80 80),Z528,Z528⟩,(R u29 Z1507 29),(R u113 Z2557 113),Z3803⟩,⟨⟨Z927,Z7490,Z927,Z927⟩,(R u100 Z1847 100),Z2820,Z4595⟩,⟨Z1108,Z2160,(R u64 (R u60 Z3063 60) 64),Z5494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5600 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1169,Z2231,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z6451 u88 88),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,Z1413,Z2453,Z3645⟩,⟨⟨(R u12 Z576 12),(R Z7312 u104 104),(R u12 Z576 12),(R u12 Z576 12)⟩,(R u93 Z1581 93),(R u60 Z2646 60),Z4219⟩,⟨⟨Z984,(R Z7514 u104 104),Z984,Z984⟩,Z1924,(R (R Z2888 u88 88) u128 128),Z5203⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5661,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1214,Z2269,Z3335⟩,⟨⟨(R u72 Z334 72),(R Z6826 u88 88),(R u72 Z334 72),(R u72 Z334 72)⟩,(R u60 (R u12 Z1432 12) 60),(R u113 Z2507 113),Z3696⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z7398 u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,(R (R (R Z1658 u80 80) u88 88) u128 128),(R u113 Z2720 113),Z4352⟩,⟨⟨Z1001,(R Z7542 u104 104),Z1001,Z1001⟩,Z1984,Z2965,Z5266⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5730 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1335,Z2329,Z3464⟩,⟨⟨Z459,Z7086,Z459,Z459⟩,(R u93 Z1484 93),(R u49 Z2524 49),Z3741⟩,⟨⟨(R u12 Z784 12),(R (R Z7424 u80 80) u88 88),(R u12 Z784 12),(R u12 Z784 12)⟩,(R u100 Z1753 100),Z2780,Z4528⟩,⟨⟨(R Z1038 u88 88),Z7615,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u45 Z2096 45),(R u127 Z3042 127),(R Z5391 u103 103)⟩⟩,⟨⟨⟨Z194,(R Z5833 u103 103),Z194,Z194⟩,Z1385,Z2382,Z3572⟩,⟨⟨Z554,Z7206,Z554,Z554⟩,(R u93 (R u78 Z1529 78) 93),(R u49 Z2579 49),Z3830⟩,⟨⟨Z933,Z7494,Z933,Z933⟩,(R u100 Z1854 100),(R Z2836 u103 103),(R Z4631 u103 103)⟩,⟨Z1120,Z2182,(R u60 Z3068 60),Z5516⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5537,(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1144 u88 88),Z2209,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z232 65),Z5855,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1396,(R u45 Z2395 45),Z3591⟩,⟨⟨(R Z559 u76 76),Z7245,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u93 (R u78 Z1534 78) 93),(R u113 Z2602 113),Z3868⟩,⟨⟨Z958,(R Z7502 u88 88),Z958,Z958⟩,(R (R u100 Z1865 100) u104 104),(R u64 Z2848 64),Z4659⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5627 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1195 u88 88),Z2242,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z300,(R Z6779 u80 80),Z300,Z300⟩,(R u12 Z1419 12),(R (R Z2484 u80 80) u128 128),Z3674⟩,⟨⟨(R u12 Z583 12),Z7318,(R u12 Z583 12),(R u12 Z583 12)⟩,(R u127 (R u93 Z1592 93) 127),(R u100 Z2670 100),Z4239⟩,⟨⟨Z990,Z7520,Z990,Z990⟩,Z1945,Z2893,Z5236⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5703,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 Z1266 29),(R u45 Z2302 45),Z3359⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z6975 u88 88),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,(R Z1461 u124 124),(R u113 Z2512 113),Z3715⟩,⟨⟨Z745,(R (R Z7403 u80 80) u104 104),Z745,Z745⟩,(R u113 (R u65 Z1695 65) 113),Z2762,Z4428⟩,⟨⟨Z1006,Z7548,Z1006,Z1006⟩,Z2032,Z2991,Z5303⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5739,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1353,(R u45 Z2335 45),Z3505⟩,⟨⟨(R u78 Z503 78),Z7091,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u93 Z1493 93),(R u113 Z2549 113),Z3767⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7437 u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1786 u36 36),Z2797,Z4536⟩,⟨⟨(R u93 Z1070 93),(R Z7675 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2122 109),(R u60 Z3055 60),Z5426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5572,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1149,Z2213,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z6265,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,Z1406,(R u109 Z2412 109),Z3619⟩,⟨⟨(R Z563 u76 76),(R (R Z7299 u80 80) u104 104),(R Z563 u76 76),(R Z563 u76 76)⟩,(R u29 Z1554 29),(R u113 Z2612 113),Z3876⟩,⟨⟨Z967,(R Z7506 u88 88),Z967,Z967⟩,(R (R u100 Z1870 100) u104 104),(R u64 Z2855 64),Z4695⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5645,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1199 u88 88),(R u60 Z2248 60),(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨(R Z322 u8 8),(R Z6794 u88 88),(R Z322 u8 8),(R Z322 u8 8)⟩,(R u60 (R u12 Z1423 12) 60),(R u49 Z2490 49),Z3682⟩,⟨⟨(R u12 Z589 12),Z7350,(R u12 Z589 12),(R u12 Z589 12)⟩,Z1606,(R u49 Z2687 49),Z4294⟩,⟨⟨Z994,(R Z7531 u104 104),Z994,Z994⟩,Z1960,(R u113 Z2934 113),Z5253⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5720,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u93 Z1287 93),(R u45 Z2312 45),Z3385⟩,⟨⟨Z406,Z7039,Z406,Z406⟩,(R (R Z1465 u76 76) u124 124),(R u113 Z2516 113),Z3721⟩,⟨⟨Z750,(R Z7407 u80 80),Z750,Z750⟩,Z1712,Z2771,Z4494⟩,⟨⟨Z1023,Z7555,Z1023,Z1023⟩,(R (R Z2052 u8 8) u36 36),(R Z2998 u124 124),Z5335⟩⟩,⟨⟨⟨Z141,Z5748,Z141,Z141⟩,Z1358,(R u109 (R u78 Z2359 78) 109),Z3542⟩,⟨⟨(R u12 Z518 12),Z7121,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u29 Z1502 29),(R u113 Z2554 113),Z3795⟩,⟨⟨Z923,(R (R Z7461 u80 80) u104 104),Z923,Z923⟩,(R u100 Z1800 100),(R u127 Z2815 127),Z4546⟩,⟨⟨(R u93 Z1083 93),Z7749,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2157,(R u60 Z3060 60),Z5462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5587,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1158,Z2223,(R Z3209 u125 125)⟩,⟨⟨(R u72 Z285 72),(R Z6313 u80 80),(R u72 Z285 72),(R u72 Z285 72)⟩,Z1410,Z2435,Z3635⟩,⟨⟨(R u12 Z572 12),Z7309,(R u12 Z572 12),(R u12 Z572 12)⟩,(R u29 Z1565 29),(R u113 Z2616 113),Z4195⟩,⟨⟨Z979,(R Z7510 u88 88),Z979,Z979⟩,(R u109 Z1906 109),Z2859,Z4704⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5657,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1205,(R u12 Z2255 12),Z3319⟩,⟨⟨(R u72 Z329 72),Z6807,(R u72 Z329 72),(R u72 Z329 72)⟩,(R u60 Z1428 60),(R u49 Z2499 49),Z3689⟩,⟨⟨(R u78 Z715 78),Z7378,(R u78 Z715 78),(R u78 Z715 78)⟩,(R (R Z1653 u80 80) u88 88),(R u113 Z2713 113),Z4328⟩,⟨⟨Z998,(R Z7539 u104 104),Z998,Z998⟩,(R Z1974 u104 104),(R u60 Z2958 60),Z5262⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5726 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1307,(R u109 Z2319 109),Z3460⟩,⟨⟨(R u65 Z446 65),(R Z7083 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u29 Z1476 29),(R u113 Z2520 113),Z3735⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z7412 u80 80),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u100 Z1749 100),Z2775,(R Z4523 u103 103)⟩,⟨⟨Z1035,(R Z7575 u88 88),Z1035,Z1035⟩,(R (R Z2056 u8 8) u36 36),(R Z3025 u63 63),Z5352⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5823 u103 103),(R u72 Z179 72),(R u72 Z179 72)⟩,Z1381,(R u109 Z2363 109),Z3563⟩,⟨⟨Z531,(R Z7195 u80 80),Z531,Z531⟩,(R u29 Z1509 29),(R u113 Z2558 113),Z3821⟩,⟨⟨Z930,Z7491,Z930,Z930⟩,(R u100 Z1848 100),(R u127 Z2822 127),Z4602⟩,⟨Z1111,Z2162,(R u64 (R u60 Z3064 60) 64),Z5499⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5601,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1172,Z2235,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u72 Z289 72),(R Z6501 u104 104),(R u72 Z289 72),(R u72 Z289 72)⟩,Z1414,(R u64 Z2454 64),Z3649⟩,⟨⟨(R u12 Z577 12),Z7313,(R u12 Z577 12),(R u12 Z577 12)⟩,(R u93 Z1582 93),(R Z2651 u36 36),(R Z4223 u103 103)⟩,⟨⟨Z985,Z7515,Z985,Z985⟩,Z1936,(R (R Z2889 u88 88) u104 104),Z5211⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5693,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1222 u8 8),(R u100 Z2270 100),Z3339⟩,⟨⟨(R Z352 u103 103),Z6832,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u60 (R u12 Z1433 12) 60),(R u113 Z2508 113),Z3704⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z7399 u80 80) u88 88),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,(R u49 (R u1 Z1669 1) 49),(R Z2731 u125 125),Z4378⟩,⟨⟨Z1002,(R Z7543 u104 104),Z1002,Z1002⟩,Z1987,Z2978,(R Z5286 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5732,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1341,(R u45 Z2330 45),Z3465⟩,⟨⟨(R u12 Z475 12),(R Z7087 u104 104),(R u12 Z475 12),(R u12 Z475 12)⟩,(R u93 Z1485 93),(R u49 Z2525 49),Z3756⟩,⟨⟨(R u12 Z796 12),(R (R Z7427 u80 80) u88 88),(R u12 Z796 12),(R u12 Z796 12)⟩,Z1755,Z2781,Z4531⟩,⟨⟨(R Z1040 u88 88),(R Z7636 u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2107,(R u127 Z3043 127),(R Z5392 u103 103)⟩⟩,⟨⟨⟨Z218,Z5838,Z218,Z218⟩,Z1389,(R u45 Z2383 45),Z3574⟩,⟨⟨Z555,(R Z7207 u104 104),Z555,Z555⟩,(R u93 Z1530 93),(R u49 Z2587 49),Z3854⟩,⟨⟨Z934,Z7495,Z934,Z934⟩,(R u100 Z1858 100),Z2840,(R Z4632 u103 103)⟩,⟨Z1131,Z2184,(R u64 (R u60 Z3069 60) 64),Z5521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5538,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1145 u88 88),Z2210,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u65 Z233 65),Z5858,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1401,(R u45 Z2397 45),Z3613⟩,⟨⟨(R Z560 u76 76),Z7275,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u93 Z1535 93),(R u113 Z2603 113),Z3873⟩,⟨⟨Z959,(R Z7503 u88 88),Z959,Z959⟩,(R (R u100 Z1866 100) u104 104),(R u64 Z2849 64),Z4675⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5633,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1196 u88 88),Z2243,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z315,(R Z6780 u80 80),Z315,Z315⟩,(R u60 Z1420 60),(R (R (R Z2485 u80 80) u104 104) u128 128),Z3675⟩,⟨⟨(R u12 Z584 12),(R Z7332 u88 88),(R u12 Z584 12),(R u12 Z584 12)⟩,(R u93 Z1593 93),(R u100 Z2673 100),Z4247⟩,⟨⟨Z991,Z7522,Z991,Z991⟩,Z1946,(R u113 Z2921 113),Z5242⟩⟩,⟨⟨⟨Z88,(R Z5717 u103 103),Z88,Z88⟩,(R u29 Z1267 29),(R u45 Z2304 45),Z3363⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z6994,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,(R (R Z1462 u76 76) u124 124),(R u113 Z2513 113),Z3716⟩,⟨⟨Z746,(R Z7404 u80 80),Z746,Z746⟩,(R u113 (R u65 Z1701 65) 113),Z2763,Z4451⟩,⟨⟨Z1007,Z7549,Z1007,Z1007⟩,Z2033,(R Z2993 u124 124),Z5305⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5741,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1354,(R u45 Z2337 45),Z3506⟩,⟨⟨(R u78 Z504 78),Z7093,(R u78 Z504 78),(R u78 Z504 78)⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2550 113),Z3773⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7438 u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1787 u36 36),Z2803,Z4538⟩,⟨⟨(R u93 Z1076 93),Z7715,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2136,(R u64 (R u60 Z3057 60) 64),Z5438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5577,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1151,Z2214,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u72 Z276 72),Z6267,(R u72 Z276 72),(R u72 Z276 72)⟩,Z1407,(R u127 (R u109 Z2420 109) 127),Z3620⟩,⟨⟨(R u12 Z566 12),(R Z7300 u80 80),(R u12 Z566 12),(R u12 Z566 12)⟩,(R u29 Z1555 29),(R u113 Z2613 113),Z3877⟩,⟨⟨Z968,(R Z7507 u88 88),Z968,Z968⟩,Z1871,Z2856,Z4696⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5648,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1200,(R u12 Z2249 12),(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨(R Z323 u8 8),Z6795,(R Z323 u8 8),(R Z323 u8 8)⟩,(R u12 Z1425 12),(R u49 Z2493 49),Z3683⟩,⟨⟨(R u12 Z590 12),Z7351,(R u12 Z590 12),(R u12 Z590 12)⟩,Z1623,(R u49 Z2688 49),Z4296⟩,⟨⟨Z995,Z7532,Z995,Z995⟩,Z1969,(R Z2942 u125 125),Z5259⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5721,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u93 Z1292 93),(R u109 Z2313 109),Z3390⟩,⟨⟨(R u65 Z434 65),Z7054,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1469 29),(R u113 Z2517 113),Z3722⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z7408 u80 80),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R Z1733 u36 36),Z2772,Z4495⟩,⟨⟨Z1024,Z7562,Z1024,Z1024⟩,(R (R Z2053 u8 8) u36 36),Z2999,Z5340⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5807,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1360,(R u109 Z2360 109),Z3543⟩,⟨⟨(R u12 Z519 12),Z7125,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u29 Z1504 29),(R u113 Z2555 113),Z3799⟩,⟨⟨Z924,(R Z7470 u80 80),Z924,Z924⟩,(R Z1817 u103 103),Z2817,Z4547⟩,⟨⟨Z1091,(R Z7798 u104 104),Z1091,Z1091⟩,Z2158,(R u60 Z3061 60),(R Z5483 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5593,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1160,Z2224,(R u127 Z3254 127)⟩,⟨⟨(R u72 Z286 72),(R Z6321 u80 80),(R u72 Z286 72),(R u72 Z286 72)⟩,Z1411,(R u64 Z2445 64),Z3642⟩,⟨⟨(R u12 Z573 12),Z7310,(R u12 Z573 12),(R u12 Z573 12)⟩,(R u29 Z1567 29),(R u113 Z2617 113),Z4211⟩,⟨⟨Z980,Z7512,Z980,Z980⟩,(R u109 Z1917 109),Z2863,Z4714⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5658,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1206,(R u60 (R u12 Z2258 12) 60),Z3325⟩,⟨⟨(R u72 Z331 72),(R Z6818 u88 88),(R u72 Z331 72),(R u72 Z331 72)⟩,(R u60 (R u12 Z1429 12) 60),(R u49 Z2505 49),Z3690⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z7380,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,(R (R (R Z1656 u80 80) u88 88) u128 128),(R u113 Z2714 113),Z4350⟩,⟨⟨Z999,(R Z7540 u104 104),Z999,Z999⟩,(R Z1976 u104 104),(R u60 Z2959 60),Z5263⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5727 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1329,(R u109 Z2322 109),Z3462⟩,⟨⟨(R u65 Z447 65),Z7084,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1477 29),(R u113 Z2521 113),Z3737⟩,⟨⟨(R Z776 u77 77),(R Z7417 u80 80),(R Z776 u77 77),(R Z776 u77 77)⟩,(R u100 Z1751 100),Z2776,(R Z4524 u103 103)⟩,⟨⟨(R Z1036 u88 88),Z7582,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2083,(R u127 Z3037 127),Z5358⟩⟩,⟨⟨⟨(R u100 (R u72 Z180 72) 100),(R Z5828 u103 103),(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,Z1383,(R u109 (R u78 Z2364 78) 109),Z3566⟩,⟨⟨Z550,Z7202,Z550,Z550⟩,(R u93 Z1527 93),(R u49 Z2576 49),Z3824⟩,⟨⟨Z931,Z7492,Z931,Z931⟩,(R u100 Z1852 100),(R u127 Z2828 127),Z4603⟩,⟨Z1114,Z2177,(R u64 (R u60 Z3065 60) 64),Z5501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5603,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1174,Z2236,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u78 Z290 78),(R Z6503 u104 104),(R u78 Z290 78),(R u78 Z290 78)⟩,(R u12 Z1416 12),(R u64 Z2455 64),Z3651⟩,⟨⟨(R u12 Z578 12),Z7314,(R u12 Z578 12),(R u12 Z578 12)⟩,(R u127 (R u93 Z1583 93) 127),(R u100 Z2660 100),Z4234⟩,⟨⟨Z986,Z7516,Z986,Z986⟩,Z1937,(R (R (R Z2890 u88 88) u104 104) u128 128),Z5217⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5694,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1226 u8 8),(R u100 Z2273 100),Z3351⟩,⟨⟨(R u72 Z380 72),(R Z6947 u88 88),(R u72 Z380 72),(R u72 Z380 72)⟩,Z1440,(R u113 Z2509 113),Z3707⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z7400 u80 80),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,(R u49 (R u1 Z1675 1) 49),Z2734,Z4379⟩,⟨⟨Z1003,(R Z7544 u104 104),Z1003,Z1003⟩,Z1996,Z2979,(R Z5287 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5733,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1343,(R u45 Z2331 45),Z3467⟩,⟨⟨(R u78 Z491 78),Z7088,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u93 Z1486 93),(R u49 Z2527 49),Z3758⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7428 u80 80) u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1763,Z2783,Z4533⟩,⟨⟨(R Z1041 u88 88),(R Z7637 u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u109 Z2110 109),(R u127 Z3044 127),Z5398⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5843,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1392,(R u45 Z2384 45),Z3575⟩,⟨⟨Z556,Z7209,Z556,Z556⟩,(R u93 Z1531 93),(R u49 Z2589 49),Z3856⟩,⟨⟨Z936,Z7496,Z936,Z936⟩,(R u100 Z1859 100),Z2843,Z4654⟩,⟨Z1140,Z2189,(R u64 (R u60 Z3070 60) 64),Z5527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5540,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1147 u88 88),Z2211,Z3158⟩,⟨⟨(R Z244 u77 77),Z5864,(R Z244 u77 77),(R Z244 u77 77)⟩,Z1402,(R u109 Z2409 109),Z3614⟩,⟨⟨(R Z561 u76 76),(R Z7293 u80 80),(R Z561 u76 76),(R Z561 u76 76)⟩,(R u93 (R u78 Z1536 78) 93),(R u113 Z2604 113),Z3874⟩,⟨⟨Z960,(R (R Z7504 u88 88) u104 104),Z960,Z960⟩,(R (R u100 Z1867 100) u104 104),Z2850,Z4676⟩⟩,⟨⟨⟨Z35,Z5638,Z35,Z35⟩,(R Z1197 u88 88),(R u60 Z2245 60),(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z320,(R Z6782 u80 80),Z320,Z320⟩,(R u12 Z1421 12),(R (R (R Z2486 u80 80) u104 104) u128 128),Z3677⟩,⟨⟨(R u12 Z585 12),Z7343,(R u12 Z585 12),(R u12 Z585 12)⟩,(R u127 (R u93 Z1594 93) 127),(R Z2676 u124 124),Z4270⟩,⟨⟨Z992,(R Z7523 u104 104),Z992,Z992⟩,Z1948,(R u113 Z2927 113),Z5247⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5718,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u93 Z1281 93),(R u45 Z2306 45),Z3366⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R Z7009 u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,(R (R Z1463 u76 76) u124 124),(R u113 Z2514 113),Z3718⟩,⟨⟨Z747,(R Z7405 u80 80),Z747,Z747⟩,(R u113 (R u65 Z1704 65) 113),Z2764,Z4452⟩,⟨⟨Z1008,Z7550,Z1008,Z1008⟩,Z2038,(R Z2995 u124 124),Z5308⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5743,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1355,(R u109 Z2356 109),Z3531⟩,⟨⟨(R Z509 u76 76),(R Z7107 u88 88),(R Z509 u76 76),(R Z509 u76 76)⟩,Z1500,(R u113 Z2552 113),Z3793⟩,⟨⟨Z894,(R Z7441 u80 80),Z894,Z894⟩,(R Z1788 u36 36),(R Z2809 u63 63),Z4539⟩,⟨⟨(R u93 Z1077 93),Z7727,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2150,(R u64 (R u60 Z3058 60) 64),Z5449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5579,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1154,Z2219,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u72 Z277 72),(R Z6307 u80 80),(R u72 Z277 72),(R u72 Z277 72)⟩,Z1408,(R u109 Z2421 109),Z3632⟩,⟨⟨(R u12 Z570 12),Z7307,(R u12 Z570 12),(R u12 Z570 12)⟩,(R u29 Z1556 29),(R u113 Z2614 113),Z3878⟩,⟨⟨Z969,(R Z7508 u88 88),Z969,Z969⟩,(R u45 Z1873 45),(R u64 Z2857 64),Z4702⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5654,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1202,(R u60 (R u12 Z2252 12) 60),(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨(R Z325 u8 8),(R Z6798 u104 104),(R Z325 u8 8),(R Z325 u8 8)⟩,(R u60 Z1426 60),(R u49 Z2494 49),Z3684⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z7370 u104 104),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u64 Z1624 64),Z2705,Z4306⟩,⟨⟨Z996,Z7533,Z996,Z996⟩,(R Z1972 u104 104),Z2946,(R Z5260 u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5723,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u93 Z1293 93),(R u109 Z2314 109),Z3434⟩,⟨⟨(R u65 Z440 65),(R Z7068 u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u29 Z1470 29),(R u113 Z2518 113),Z3724⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z7409 u80 80),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R Z1735 u36 36),Z2773,Z4519⟩,⟨⟨Z1025,(R Z7567 u88 88),Z1025,Z1025⟩,(R Z2054 u8 8),(R u60 Z3007 60),Z5341⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5809,(R u72 Z173 72),(R u72 Z173 72)⟩,Z1375,(R u109 Z2361 109),Z3547⟩,⟨⟨(R u12 Z522 12),Z7155,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u29 Z1505 29),(R u113 Z2556 113),Z3800⟩,⟨⟨Z926,(R Z7489 u88 88),Z926,Z926⟩,(R u100 Z1846 100),(R u127 Z2818 127),Z4548⟩,⟨Z1096,Z2159,(R u60 Z3062 60),Z5489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5599,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1167,Z2225,(R u127 Z3255 127)⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z6369 u104 104),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,Z1412,(R u64 Z2452 64),Z3644⟩,⟨⟨(R u12 Z574 12),Z7311,(R u12 Z574 12),(R u12 Z574 12)⟩,(R u93 Z1580 93),Z2628,Z4212⟩,⟨⟨Z983,Z7513,Z983,Z983⟩,(R Z1920 u103 103),Z2867,Z4716⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5659,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1212,(R u60 (R u12 Z2261 12) 60),Z3333⟩,⟨⟨(R u72 Z332 72),(R Z6823 u88 88),(R u72 Z332 72),(R u72 Z332 72)⟩,(R u60 Z1431 60),(R u113 Z2506 113),Z3691⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z7381,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,(R (R (R Z1657 u80 80) u88 88) u128 128),(R u113 Z2719 113),Z4351⟩,⟨⟨Z1000,(R Z7541 u104 104),Z1000,Z1000⟩,Z1983,(R u60 Z2962 60),Z5264⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5728 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1330,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3463⟩,⟨⟨(R Z455 u77 77),Z7085,(R Z455 u77 77),(R Z455 u77 77)⟩,(R u29 Z1483 29),Z2522,Z3739⟩,⟨⟨(R u12 Z783 12),(R (R Z7423 u80 80) u88 88),(R u12 Z783 12),(R u12 Z783 12)⟩,(R u100 Z1752 100),Z2777,Z4527⟩,⟨⟨(R Z1037 u88 88),Z7585,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u45 Z2084 45),(R u127 Z3038 127),Z5368⟩⟩,⟨⟨⟨(R u100 (R u72 Z186 72) 100),(R Z5830 u103 103),(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,Z1384,(R u109 (R u78 Z2365 78) 109),Z3569⟩,⟨⟨Z551,(R Z7203 u88 88),Z551,Z551⟩,(R u93 Z1528 93),(R u49 Z2578 49),Z3827⟩,⟨⟨Z932,(R Z7493 u104 104),Z932,Z932⟩,(R u100 Z1853 100),(R u127 Z2831 127),Z4604⟩,⟨Z1119,Z2178,(R u60 Z3066 60),Z5510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5604,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1190,Z2237,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u78 Z291 78),Z6753,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u60 Z1417 60),Z2457,Z3671⟩,⟨⟨(R u12 Z579 12),Z7315,(R u12 Z579 12),(R u12 Z579 12)⟩,(R u93 Z1590 93),Z2661,Z4235⟩,⟨⟨Z988,Z7517,Z988,Z988⟩,Z1940,(R (R (R Z2891 u88 88) u104 104) u128 128),Z5224⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5698,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1254,(R (R Z2291 u76 76) u124 124),Z3352⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z6951 u104 104),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,Z1441,(R u113 Z2510 113),Z3708⟩,⟨⟨Z724,(R Z7401 u80 80),Z724,Z724⟩,(R u49 (R u1 Z1678 1) 49),Z2750,Z4402⟩,⟨⟨Z1004,Z7546,Z1004,Z1004⟩,Z2001,Z2989,Z5293⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5736,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1344,(R u45 Z2332 45),Z3498⟩,⟨⟨(R u78 Z492 78),Z7089,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u93 Z1489 93),(R u49 Z2528 49),Z3759⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7435 u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1765,Z2785,Z4534⟩,⟨⟨Z1042,(R Z7640 u88 88),Z1042,Z1042⟩,(R u109 Z2116 109),(R Z3049 u124 124),Z5403⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5845,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1394,(R u45 Z2386 45),Z3578⟩,⟨⟨Z557,(R Z7227 u88 88),Z557,Z557⟩,(R u93 (R u78 Z1532 78) 93),(R u49 Z2590 49),Z3861⟩,⟨⟨Z941,Z7497,Z941,Z941⟩,(R u100 Z1860 100),Z2846,Z4655⟩,⟨(R Z1142 u88 88),Z2197,(R u64 (R u60 Z3071 60) 64),Z5533⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15822 ok15822)
