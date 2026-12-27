import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s40031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023609) (lf 1130538760359821392) (lf 57349)) (node (lf 1253401) (lf 878296495806578716) (lf 8560226081394077073430) (lf 1253401)) (node (lf 134702322458773) (lf 711654507863588892) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916693) (lf 1130484879457419272) (lf 14295916693) (lf 14295916693))) (node (node (lf 13355901063) (lf 3326231) (lf 7305658325498614562824) (lf 13355901063)) (node (lf 18144022470681) (lf 878307492667850806) (lf 8560081973902582349860) (lf 18144022470681)) (node (lf 1548443) (lf 8264925058224903012382) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 747682759824424974) (lf 6510321741) (lf 6510321741))) (node (node (lf 2080514063) (lf 3342663) (lf 9076842996352382992396) (lf 2080514063)) (node (lf 15637815463) (lf 7084234350616960499728) (lf 8560172056890246201400) (lf 15637815463)) (node (lf 1663171) (lf 8265096202707324796972) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1130534358420930582) (lf 7315693605) (lf 7315693605))) (node (node (lf 14161191059) (lf 3506557) (lf 1107966880112705556) (lf 14161191059)) (node (lf 91276186993368266130636814) (lf 1008885489690476560) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724033677) (lf 100063880216630) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 882802294390292528) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 1597575) (lf 8523800687) (lf 1130538762238869612) (lf 1597575)) (node (lf 10268893333) (lf 85770363232284) (lf 882796790993436704) (lf 10268893333)) (node (lf 65424633258023) (lf 783712105391308828) (lf 65424633258023) (lf 65424633258023)) (node (lf 12617996332616565440534) (lf 936833943771676680) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 84122371432581) (lf 3277089) (lf 8707745983091911983112) (lf 84122371432581)) (node (lf 35736342700049) (lf 963877535526600768) (lf 8560226089090658467876) (lf 35736342700049)) (node (lf 4362575901) (lf 864777998195752990) (lf 4362575901) (lf 4362575901)) (node (lf 794719) (lf 1098963530759962638) (lf 794719) (lf 794719))) (node (node (lf 783713206245908614) (lf 3424597) (lf 6125057700878335901710) (lf 783713206245908614)) (node (lf 1044931881714614408) (lf 702640715162943504) (lf 9003074058645175894072) (lf 1044931881714614408)) (node (lf 4899528711) (lf 864786790799114286) (lf 4899528711) (lf 4899528711)) (node (lf 7986815079) (lf 138001997414432) (lf 7986815079) (lf 7986815079))) (node (node (lf 83418980840614172431630340) (lf 774708755769425936) (lf 7674737328758622568468) (lf 83418980840614172431630340)) (node (lf 8781505959233624260750) (lf 711652308840333336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449698375) (lf 7896125303430559924288) (lf 7449698375) (lf 7449698375)) (node (lf 7449944145) (lf 882806692436803640) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 5534689829625983565832) (lf 4630683653)) (node (lf 1269899) (lf 107212987924510) (lf 1071957873766367264) (lf 1269899)) (node (lf 1515577) (lf 7822284264148849655836) (lf 1515577) (lf 1515577)) (node (lf 1761493) (lf 698140415009931276) (lf 1761493) (lf 1761493))) (node (node (lf 15944059559947) (lf 3506477) (lf 9003056017858387312648) (lf 15944059559947)) (node (lf 10773132750418740527108) (lf 8456306755) (lf 8707908129171172032550) (lf 10773132750418740527108)) (node (lf 4228309039) (lf 86869875327006) (lf 4228309039) (lf 4228309039)) (node (lf 15101321425) (lf 1130512368053829652) (lf 15101321425) (lf 15101321425))) (node (node (lf 26940249612301) (lf 3375457) (lf 8781478919489890746382) (lf 26940249612301)) (node (lf 33538393350181) (lf 774698309066784784) (lf 9076843027138708570180) (lf 33538393350181)) (node (lf 57729796874249) (lf 963865986091106350) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 828752501791981604) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822122132367603810436) (lf 107212048416784) (lf 828744798566613014) (lf 7822122132367603810436)) (node (lf 106114751783057) (lf 810731500642664472) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510223433) (lf 117656066375752) (lf 6510223433) (lf 6510223433)) (node (lf 111830139851395719213236274) (lf 936856485035114564) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 2617319431) (lf 3195149) (lf 8781325793804024987656) (lf 2617319431)) (node (lf 18144022421519) (lf 878307492130979886) (lf 1107999865461932064) (lf 18144022421519)) (node (lf 12416639129) (lf 954848891365916700) (lf 12416639129) (lf 12416639129)) (node (lf 1827037) (lf 936833944040112140) (lf 1827037) (lf 1827037))) (node (node (lf 112709673787525) (lf 3391803) (lf 1107962482066194444) (lf 112709673787525)) (node (lf 10847144907794593103878) (lf 117656200593475) (lf 8560181059691454447664) (lf 10847144907794593103878)) (node (lf 4362543153) (lf 8264961094718503436332) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 1130494776001740822) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559503) (lf 3277173) (lf 6789077440436839301140) (lf 114910844559503)) (node (lf 130304812884109) (lf 864770298124697616) (lf 8707908152260916215888) (lf 130304812884109)) (node (lf 59928820162629) (lf 98964368588852) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930564993069) (lf 1130511269750145062) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 84023517546404981246148614) (lf 83567716098072) (lf 8560081966206000955414) (lf 84023517546404981246148614)) (node (lf 31339638579221) (lf 963853888912949272) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 137998641618964) (lf 1728595) (lf 1728595)) (node (lf 65428660084791) (lf 1062958374113345606) (lf 65428660084791) (lf 65428660084791))))) (node (node (node (node (lf 155655) (lf 1908921) (lf 1130534363923857512) (lf 155655)) (node (lf 18143619768329) (lf 878307490923020316) (lf 9076734915458884042774) (lf 18143619768329)) (node (lf 9002839869819446395028) (lf 711654511353249820) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416773) (lf 137997836353544) (lf 16443416773) (lf 16443416773))) (node (node (lf 13745036271623) (lf 3440925) (lf 7674638242969750470664) (lf 13745036271623)) (node (lf 18144022437905) (lf 954863182198366262) (lf 7305739405685070168100) (lf 18144022437905)) (node (lf 1564827) (lf 810734799177547806) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 828747553117241358) (lf 8389369941) (lf 8389369941))) (node (node (lf 81604190059559036492267526) (lf 3391821) (lf 6051198666989325418510) (lf 81604190059559036492267526)) (node (lf 12416589989) (lf 684626316519211024) (lf 8560181064089500958776) (lf 12416589989)) (node (lf 97926090784102505085681668) (lf 1008900882853265452) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 1130538756467507222) (lf 15906709733) (lf 15906709733))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7674638249566820237332) (lf 7748434236364146507923)) (node (lf 97318524477583) (lf 6346382606463792283672) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 954863184882860086) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 936845489918836784) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 1335443) (lf 8523849793) (lf 1130538762373087342) (lf 1335443)) (node (lf 10268876937) (lf 878297595452440606) (lf 882802288551657504) (lf 10268876937)) (node (lf 105015777091735) (lf 7527082315773431414812) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134423) (lf 1062934733338279944) (lf 14430134423) (lf 14430134423))) (node (node (lf 684626317392527492) (lf 3260709) (lf 8560181037701221892104) (lf 684626317392527492)) (node (lf 87045020344130017658339344) (lf 105564056043584) (lf 9076734923155465437220) (lf 87045020344130017658339344)) (node (lf 8389107765) (lf 1008893184392626206) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 1130485979774369812) (lf 8523604055) (lf 8523604055))) (node (node (lf 18143082831885) (lf 3408215) (lf 7305649321597894688782) (lf 18143082831885)) (node (lf 3154485291) (lf 7084261372214724771856) (lf 8707755023276515573828) (lf 3154485291)) (node (lf 126457193447558) (lf 8265006131814288850990) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449927751) (lf 138004279394336) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108257235091) (lf 878297594512916496) (lf 9076689878363098628116) (lf 117108257235091)) (node (lf 4362477615) (lf 6641602569237720039448) (lf 4362477615) (lf 4362477615)) (node (lf 6375923727) (lf 954868682440998976) (lf 6375923727) (lf 6375923727)) (node (lf 7449747505) (lf 936849887965347896) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 7305577260705321746440) (lf 11074084997)) (node (lf 51129505521677) (lf 783720904101576748) (lf 1044942872669356064) (lf 51129505521677)) (node (lf 35737953542169) (lf 864776898818342940) (lf 35737953542169) (lf 35737953542169)) (node (lf 1761433) (lf 738675560435449868) (lf 1761433) (lf 1761433))) (node (node (lf 42333143965709) (lf 3506479) (lf 9076861008551869251592) (lf 42333143965709)) (node (lf 12148121765) (lf 112158508154947) (lf 7231952435987167510576) (lf 12148121765)) (node (lf 8523341871) (lf 7527055302971760164908) (lf 8523341871) (lf 8523341871)) (node (lf 942181) (lf 1130531059751780372) (lf 942181) (lf 942181))) (node (node (lf 44532435656713) (lf 3195235) (lf 8560181040999756775438) (lf 44532435656713)) (node (lf 33538124849165) (lf 8264925050528321617936) (lf 8560226107782356140102) (lf 33538124849165)) (node (lf 1663051) (lf 95665968349230) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 936838887815544859) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957885309060) (lf 711652308504789016) (lf 1044917583901622294) (lf 7822230220957885309060)) (node (lf 12953460881) (lf 810731504266543128) (lf 12953460881) (lf 12953460881)) (node (lf 6510223377) (lf 8456732744) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 1062957274601717828) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4764852231) (lf 3162383) (lf 828737101985218568) (lf 4764852231)) (node (lf 86440483642843358226989070) (lf 107214061240366) (lf 1071986461069115424) (lf 86440483642843358226989070)) (node (lf 12953526453) (lf 1008892086760243228) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 1130533258238197772) (lf 1827027) (lf 1827027))) (node (node (lf 95118293049477) (lf 3350935) (lf 7674638245168773726220) (lf 95118293049477)) (node (lf 15503581351) (lf 123158389555296) (lf 8560226095687728234544) (lf 15503581351)) (node (lf 869299194305118384) (lf 864785694777147436) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925315) (lf 1130504671606538262) (lf 1925315) (lf 1925315))) (node (node (lf 114910844559497) (lf 3252619) (lf 8559964871516177481748) (lf 114910844559497)) (node (lf 8707709976289488486540) (lf 864770301614358544) (lf 8781713142954398154832) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 7896161325630509187124) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1130517866820010022) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171548823) (lf 918841536568459288) (lf 7674674279463350894614) (lf 118208171548823)) (node (lf 33538930286613) (lf 918817895189413912) (lf 33538930286613) (lf 33538930286613)) (node (lf 16309182611) (lf 96767426125872) (lf 16309182611) (lf 16309182611)) (node (lf 13798732086116386258998) (lf 1098987171132375110) (lf 13798732086116386258998) (lf 13798732086116386258998))))) (node (node (node (node (lf 1106053) (lf 1040507) (lf 1130538761970434152) (lf 1106053)) (node (lf 31338296188949) (lf 918841536836894748) (lf 8781713111068560949270) (lf 31338296188949)) (node (lf 31339772796967) (lf 774704902646890524) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 792718755695558664) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 79791760533807327459983364) (lf 3359007) (lf 7231952413996934955016) (lf 79791760533807327459983364)) (node (lf 53328528793617) (lf 100066497904694) (lf 8560172045895129923620) (lf 53328528793617)) (node (lf 2056371) (lf 8264961087021922041886) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 891797947900542990) (lf 8389369885) (lf 8389369885))) (node (node (lf 96216999387271) (lf 3539277) (lf 738668406630514702) (lf 96216999387271)) (node (lf 15637880997) (lf 6420169578360718196752) (lf 8560226100085774745656) (lf 15637880997)) (node (lf 117111747289221) (lf 7822230230848925761582) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 96767425511456) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190509587) (lf 734170311808974864) (lf 7305739396888977145876) (lf 46731190509587)) (node (lf 131404458746023) (lf 8264843990133075312664) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132620) (lf 1008906380545622070) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040935598) (lf 1062946279485440048) (lf 16040935598) (lf 16040935598)))) (node (node (node (lf 872488965) (lf 1024065) (lf 6789032397843495747592) (lf 872488965)) (node (lf 1269787) (lf 878307491057238046) (lf 1062946276330831904) (lf 1269787)) (node (lf 135802505322647) (lf 810733703155580956) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430036119) (lf 1098963530357309448) (lf 14430036119) (lf 14430036119))) (node (node (lf 2885804043) (lf 3211559) (lf 9076689871766028861448) (lf 2885804043)) (node (lf 303139) (lf 112163272884296) (lf 8781713118765142343716) (lf 303139)) (node (lf 12953559221) (lf 918821193724297246) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 1130493676355878932) (lf 15101321431) (lf 15101321431))) (node (node (lf 26939175854089) (lf 3539287) (lf 9002749776382260445198) (lf 26939175854089)) (node (lf 11611234443) (lf 711647914417700880) (lf 8560226106682844512324) (lf 11611234443)) (node (lf 57729259987013) (lf 1008901980485648430) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 138004682096672) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339658901) (lf 107212047974416) (lf 9076734914359372414996) (lf 99516339658901)) (node (lf 3288702993) (lf 774702707113295896) (lf 3288702993) (lf 3288702993)) (node (lf 12322920481182422974478) (lf 1008911877969543232) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 893009) (lf 1062950677531951160) (lf 893009) (lf 893009)))) (node (node (node (lf 13221601413) (lf 3227913) (lf 675614713043927048) (lf 13221601413)) (node (lf 85837127663780156267462668) (lf 94568939323436) (lf 936857579513495584) (lf 85837127663780156267462668)) (node (lf 1405158271937331224) (lf 85770229055516) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1843353) (lf 792718755963994124) (lf 1843353) (lf 1843353))) (node (node (lf 81000833945388945089052676) (lf 3309873) (lf 666609712812425228) (lf 81000833945388945089052676)) (node (lf 15369412773) (lf 963886874261880899) (lf 8781478938181588418608) (lf 15369412773)) (node (lf 12953575583) (lf 783720901618548780) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 1130534358286712852) (lf 843843) (lf 843843))) (node (node (lf 82209907429036952849072140) (lf 3260777) (lf 8781587005880947834894) (lf 82209907429036952849072140)) (node (lf 90673421238059478307651596) (lf 7084360451406527102992) (lf 9076734941847163109446) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 864790089333997620) (lf 15772262603) (lf 15772262603)) (node (lf 1908965) (lf 1044925283906158628) (lf 1908965) (lf 1908965))) (node (node (lf 47832447000599) (lf 783709901133471768) (lf 6493992586751244533782) (lf 47832447000599)) (node (lf 12282405043) (lf 819738703521300504) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 1008922873085821012) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329169461) (lf 1098986071620747332) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 9597689991) (lf 3457297) (lf 1044909887320227848) (lf 9597689991)) (node (lf 86441664369572064459407374) (lf 95668451393582) (lf 1108019656671526944) (lf 86441664369572064459407374)) (node (lf 1581241) (lf 7084324430306089467934) (lf 1581241) (lf 1581241)) (node (lf 1728715) (lf 1130538755796418572) (lf 1728715) (lf 1728715))) (node (node (lf 6346382602072256233604) (lf 3195205) (lf 8707745985290935238668) (lf 6346382602072256233604)) (node (lf 100617059360903) (lf 8456732739) (lf 8707908134668730171440) (lf 100617059360903)) (node (lf 106115624272048) (lf 1008900880974020652) (lf 106115624272048) (lf 106115624272048)) (node (lf 8929278100447367282850) (lf 1130512368188047382) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 936845489248256140) (lf 3449251) (lf 828743699054985236) (lf 936845489248256140)) (node (lf 26941189349415) (lf 963849490866438160) (lf 9076861061328427384936) (lf 26941189349415)) (node (lf 100344827939107644646129676) (lf 1008905280899776564) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307833233580) (lf 1130533259983028262) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 100615985488007) (lf 89620399226904) (lf 8560172038198548529174) (lf 100615985488007)) (node (lf 64324987297813) (lf 954846692342661144) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 130852286586990) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 1044949473161969744) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1597573) (lf 2056427) (lf 1130537662727225452) (lf 1597573)) (node (lf 10330428900450345598996) (lf 963877533110681628) (lf 936838887815544864) (lf 10330428900450345598996)) (node (lf 31339772698647) (lf 774704906270769180) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317907527) (lf 882790748243132424) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 9740205143287027277828) (lf 3490079) (lf 8707691939896383438856) (lf 9740205143287027277828)) (node (lf 53328528777241) (lf 918841539252813888) (lf 8707755005684329529380) (lf 53328528777241)) (node (lf 9224227824150015983770) (lf 7527136360068471586846) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 1130531059349127182) (lf 14832803997) (lf 14832803997))) (node (node (lf 6420178585566483398790) (lf 3457359) (lf 891790796242812942) (lf 6420178585566483398790)) (node (lf 15637815433) (lf 702640711539064848) (lf 9076734934150581715000) (lf 15637815433)) (node (lf 1026937276495052932) (lf 7527091332868290822190) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 138001057775648) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801155093) (lf 878287698908119056) (lf 7305793440084505690132) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 6420178589958019465240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376005703) (lf 1008911876090298432) (lf 6376005703) (lf 6376005703)) (node (lf 909421) (lf 1098975076504469552) (lf 909421) (lf 909421)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 6051171642093026263048) (lf 1409392645)) (node (lf 221195) (lf 954849988058832926) (lf 891813885987192864) (lf 221195)) (node (lf 9076653869361651925142) (lf 8264961085922410414108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 698136016963354636) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 11476787339) (lf 3326247) (lf 9002947931467330224136) (lf 11476787339)) (node (lf 1368227) (lf 117660831105096) (lf 8781541983078813581350) (lf 1368227)) (node (lf 12685058205) (lf 963857189998084126) (lf 12685058205) (lf 12685058205)) (node (lf 53332689952801) (lf 1130504671472320532) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 44533509398543) (lf 3473755) (lf 8560081961807954444302) (lf 44533509398543)) (node (lf 1417261) (lf 7084324422609508073488) (lf 9076734940747651481668) (lf 1417261)) (node (lf 57729259986953) (lf 918829989817319470) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 138005219033120) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525670533) (lf 89619862355984) (lf 8781713109969049321492) (lf 117108525670533)) (node (lf 106114751783085) (lf 783709906368053272) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436448841) (lf 112158508154952) (lf 5436448841) (lf 5436448841)) (node (lf 860209) (lf 1130537659237564472) (lf 860209) (lf 860209)))) (node (node (node (lf 7231862348606289805445) (lf 3457291) (lf 7305586267904576503816) (lf 7231862348606289805445)) (node (lf 990895282651873428) (lf 94568939749420) (lf 1107994367903711264) (lf 990895282651873428)) (node (lf 12416639157) (lf 918820094346887196) (lf 12416639157) (lf 12416639157)) (node (lf 778315) (lf 882790748511567884) (lf 778315) (lf 778315))) (node (node (lf 95117487743115) (lf 3211577) (lf 882782497342226444) (lf 95117487743115)) (node (lf 1368103) (lf 116556688949315) (lf 8707746005082144538672) (lf 1368103)) (node (lf 1581121) (lf 8264952087519248678956) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 137998775877654) (lf 1990885) (lf 1990885))) (node (node (lf 97316511015053) (lf 3482023) (lf 9076842997451894620174) (lf 97316511015053)) (node (lf 103915728511117) (lf 7084369458605781860368) (lf 9076843028238220197958) (lf 103915728511117)) (node (lf 44535388921925) (lf 918833285130944564) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 792724804284579878) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447049751) (lf 819738699561877528) (lf 7305658333195195957270) (lf 47832447049751)) (node (lf 16308953267) (lf 8265006119719660945432) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556881) (lf 117656200904790) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443547829) (lf 936857584546742342) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10134610055) (lf 3277077) (lf 1107960283042938888) (lf 10134610055)) (node (lf 999886538786652302) (lf 98960878886964) (lf 6789194542823244169252) (lf 999886538786652302)) (node (lf 94905178124558540946620442) (lf 774706005648179230) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 85221680873486) (lf 1663131) (lf 1663131))) (node (node (lf 7527046286980775231620) (lf 3342661) (lf 8707800028486463782924) (lf 7527046286980775231620)) (node (lf 11208532105) (lf 6346364587667236257808) (lf 8781713125362212110384) (lf 11208532105)) (node (lf 614467) (lf 7896125292435443646508) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1130531059885998102) (lf 7047258181) (lf 7047258181))) (node (node (lf 1543675923) (lf 3391869) (lf 1044916484389994516) (lf 1543675923)) (node (lf 61026184060943) (lf 918813497142902800) (lf 9076870070726705397868) (lf 61026184060943)) (node (lf 112713566560397) (lf 7527136373262611120182) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307430383788) (lf 1107976778201088038) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7896026205551489900690) (lf 107212585287704) (lf 8560181045397803286550) (lf 7896026205551489900690)) (node (lf 101716973625493) (lf 1008889887871205400) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200348022960848916) (lf 1130480481410842632) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023669) (lf 1130534362313244752) (lf 2023669) (lf 2023669)))))) (node (node (node (node (node (lf 155653) (lf 2007273) (lf 1062977065811017832) (lf 155653)) (node (lf 18143619768341) (lf 783715955829489692) (lf 8707800033984021921814) (lf 18143619768341)) (node (lf 6936804533563976614036) (lf 7526983236581629083676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 698140414741495816) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 13356032135) (lf 3424537) (lf 8781397851398063046664) (lf 13356032135)) (node (lf 18144022470673) (lf 100066497462326) (lf 8707655926492527198244) (lf 18144022470673)) (node (lf 2056381) (lf 783713204902936606) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 1130494775464869902) (lf 8389402717) (lf 8389402717))) (node (node (lf 3154255887) (lf 3375433) (lf 8781713105571002810380) (lf 3154255887)) (node (lf 12416508041) (lf 684626313029550096) (lf 8707746009480191049784) (lf 12416508041)) (node (lf 1728707) (lf 954857687324721196) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1098963531296833558) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013723795) (lf 3539325) (lf 6493992585651732906004) (lf 12013723795)) (node (lf 91277957943850287122169894) (lf 1008885489824694288) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 100064014434358) (lf 130306155323533) (lf 130306155323533)) (node (lf 909359) (lf 1130511270421233712) (lf 909359) (lf 909359)))) (node (node (node (lf 1204363) (lf 115457101795695841518534718) (lf 1099009161364930670) (lf 1204363)) (node (lf 10268893321) (lf 107212853723164) (lf 891803990382395424) (lf 10268893321)) (node (lf 34638307581975) (lf 783712105525526556) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672278) (lf 1130517864806744072) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 9731907717) (lf 3178789) (lf 9002893888271801679880) (lf 9731907717)) (node (lf 53328528744465) (lf 105564056027200) (lf 8707800041680603316260) (lf 53328528744465)) (node (lf 8389140541) (lf 864777998329970718) (lf 8389140541) (lf 8389140541)) (node (lf 8523620447) (lf 1107970730014720014) (lf 8523620447) (lf 8523620447))) (node (node (lf 783713206178758790) (lf 3473749) (lf 6493992582353198022670) (lf 783713206178758790)) (node (lf 1044936279761125512) (lf 6346391609265000529936) (lf 9076861034940148318264) (lf 1044936279761125512)) (node (lf 98531217821732469624815622) (lf 7527136368864564609070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 114359611818016) (lf 7047274567) (lf 7047274567))) (node (node (lf 83418980840616371454885892) (lf 774698305241579536) (lf 8560181044298291658772) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 8264852997332330070040) (lf 1450033) (lf 1450033)) (node (lf 5033746447) (lf 918839885421969472) (lf 5033746447) (lf 5033746447)) (node (lf 7449944113) (lf 1130511270958104632) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 666607513789169672) (lf 4630814725)) (node (lf 1286173) (lf 89620801896478) (lf 1107986671322202144) (lf 1286173)) (node (lf 35737953558581) (lf 7896071240443822080028) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430150809) (lf 1130485979237498892) (lf 14430150809) (lf 14430150809))) (node (node (lf 42332338626571) (lf 3359023) (lf 9076842994153359736840) (lf 42332338626571)) (node (lf 10773348923200854310916) (lf 13087260744) (lf 9076843010646034153510) (lf 10773348923200854310916)) (node (lf 4228309023) (lf 6715398563727063498796) (lf 4228309023) (lf 4228309023)) (node (lf 15101305041) (lf 936833944576983060) (lf 15101305041) (lf 15101305041))) (node (node (lf 44532435656717) (lf 3408225) (lf 8560172033800502018062) (lf 44532435656717)) (node (lf 26941055082509) (lf 7084333429808762830864) (lf 8781713136357328388164) (lf 26941055082509)) (node (lf 12101424440460528091144) (lf 963865986225324078) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577781927) (lf 882795697320525860) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230220957885309074) (lf 734172511369134104) (lf 882787994900365334) (lf 7822230220957885309074)) (node (lf 12953460909) (lf 7896017195049270280216) (lf 12953460909) (lf 12953460909)) (node (lf 663625) (lf 117656200593480) (lf 663625) (lf 663625)) (node (lf 16577896691) (lf 1130517868833275972) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4764803079) (lf 3244301) (lf 9076473698983914684424) (lf 4764803079)) (node (lf 34636831121431) (lf 95662343831587) (lf 1062977062656868384) (lf 34636831121431)) (node (lf 1515703) (lf 8265105201110486532124) (lf 1515703) (lf 1515703)) (node (lf 1810635) (lf 1044920335097200652) (lf 1810635) (lf 1810635))) (node (node (lf 95118293082253) (lf 3473723) (lf 6493992581253686394892) (lf 95118293082253)) (node (lf 10847144912192639614982) (lf 117660831432790) (lf 8707755012281399296048) (lf 10847144912192639614982)) (node (lf 4362543137) (lf 864785691287486508) (lf 4362543137) (lf 4362543137)) (node (lf 1892547) (lf 792718756635082774) (lf 1892547) (lf 1892547))) (node (node (lf 97316510998665) (lf 3342709) (lf 7231799298206673846292) (lf 97316510998665)) (node (lf 6936768500368374268044) (lf 7527136352371890192400) (lf 8781695128555888640080) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 98964502806580) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 891803996086911014) (lf 8389501005) (lf 8389501005))) (node (node (lf 84023517546408279848181766) (lf 107212584845336) (lf 8781442895090918227990) (lf 84023517546408279848181766)) (node (lf 29140480991253) (lf 1008889885857742872) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 16844587035) (lf 5839167571) (lf 5839167571)) (node (lf 69826975031351) (lf 1130533262130511942) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 286727) (lf 135256306679992) (lf 1099005862830047336) (lf 286727)) (node (lf 31338296188951) (lf 85766739353628) (lf 8707908120375079010326) (lf 31338296188951)) (node (lf 9002857884217955877012) (lf 711654511487467548) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295802005) (lf 738675560167014408) (lf 14295802005) (lf 14295802005))) (node (node (lf 40133315338247) (lf 3473693) (lf 8560081958509419560968) (lf 40133315338247)) (node (lf 35736342749209) (lf 963877534855512118) (lf 7674674287159932289060) (lf 35736342749209)) (node (lf 2056383) (lf 7084369466302363254814) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 1130504671069667342) (lf 6241820701) (lf 6241820701))) (node (node (lf 87420906365067) (lf 3440973) (lf 675618011578810382) (lf 87420906365067)) (node (lf 11879620745) (lf 684626316653428752) (lf 8707755016679445807160) (lf 11879620745)) (node (lf 97926681079912863791333380) (lf 1008900882987483180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 90170355646496) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220629) (lf 3441023) (lf 8560081965106489327636) (lf 1220629)) (node (lf 131403519221927) (lf 6641530511643681980440) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 963870384137617462) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040935654) (lf 1130517867491098672) (lf 16040935654) (lf 16040935654)))) (node (node (node (lf 1597587) (lf 1040481) (lf 1130538762775740532) (lf 1597587)) (node (lf 12416393365) (lf 810734798842003486) (lf 891809487940616224) (lf 12416393365)) (node (lf 101717107859607) (lf 7822230220953321111580) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038151) (lf 1130533257969762312) (lf 14967038151) (lf 14967038151))) (node (node (lf 1138699) (lf 3309861) (lf 8707754990291166740488) (lf 1138699)) (node (lf 87046200935750735069642768) (lf 105561572532288) (lf 8707908128071660404772) (lf 87046200935750735069642768)) (node (lf 4094009373) (lf 86869740683294) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 85222083526676) (lf 6376054815) (lf 6376054815))) (node (node (lf 26939175854093) (lf 3424599) (lf 7674584203072756809742) (lf 26939175854093)) (node (lf 3154468875) (lf 711647910793822224) (lf 8781541999571487998020) (lf 3154468875)) (node (lf 1035945575395639430) (lf 864786794288775214) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 129752774836256) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339626131) (lf 810737552788455440) (lf 8560226080294565445652) (lf 99516339626131)) (node (lf 3288719377) (lf 774702703623634968) (lf 3288719377) (lf 3288719377)) (node (lf 7449665551) (lf 954868682575216704) (lf 7449665551) (lf 7449665551)) (node (lf 893033) (lf 1130517868027969592) (lf 893033) (lf 893033)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 7674512142180183867400) (lf 13221568645)) (node (lf 85835946946058649289785356) (lf 878297596391964716) (lf 1062957271447273504) (lf 85835946946058649289785356)) (node (lf 11511056563710617616408) (lf 918820090991411228) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1843413) (lf 1130493675819008012) (lf 1843413) (lf 1843413))) (node (node (lf 42334217707533) (lf 3522863) (lf 9003083039456151584776) (lf 42334217707533)) (node (lf 11611185285) (lf 112163273277516) (lf 7305739412282139934768) (lf 11611185285)) (node (lf 8523341855) (lf 7822203208151649861676) (lf 8523341855) (lf 8523341855)) (node (lf 827459) (lf 1062934734143586324) (lf 827459) (lf 827459))) (node (node (lf 44533509398537) (lf 3342691) (lf 8707754993589701623822) (lf 44533509398537)) (node (lf 59926403915789) (lf 783705508321542160) (lf 8707800060372300988486) (lf 59926403915789)) (node (lf 630859) (lf 7896026217641687826484) (lf 630859) (lf 630859)) (node (lf 7047274569) (lf 936838892849070116) (lf 7047274569) (lf 7047274569))) (node (node (lf 1237015) (lf 878288798956634136) (lf 1062931982679539734) (lf 1237015)) (node (lf 864788446912544912) (lf 7084369463003828371480) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 663569) (lf 963882478899740748) (lf 663569) (lf 663569)) (node (lf 9224480056519836713138) (lf 1130533261996294212) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2617434119) (lf 3244303) (lf 882780298318970888) (lf 2617434119)) (node (lf 86441664234464075638292494) (lf 918841538044854318) (lf 1099008059235991584) (lf 86441664234464075638292494)) (node (lf 1515701) (lf 1008892086894460956) (lf 1515701) (lf 1515701)) (node (lf 1827019) (lf 1071941932861472780) (lf 1827019) (lf 1827019))) (node (node (lf 112710479093893) (lf 3375425) (lf 8560081960708442816524) (lf 112710479093893)) (node (lf 12282290311) (lf 123153758814275) (lf 8707800048277673082928) (lf 12282290311)) (node (lf 869299194305118384) (lf 864785694911365164) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 882790749182656534) (lf 1925283) (lf 1925283))) (node (node (lf 792713258540826760) (lf 3277175) (lf 8707538824106122330132) (lf 792713258540826760)) (node (lf 8707709974640019669132) (lf 864770301748576272) (lf 9076861048134287851600) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 8265096207105371308084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 1044926383417786406) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615985488019) (lf 954852741401444376) (lf 8781478923887937257494) (lf 100615985488019)) (node (lf 31339638464533) (lf 918817895323631640) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 107762542403652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798700558169410289718) (lf 1130537660177088582) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1138821) (lf 1007731) (lf 1071986464089030764) (lf 1138821)) (node (lf 31337759285257) (lf 954848888547205148) (lf 9076861016248450646038) (lf 31337759285257)) (node (lf 65424767508531) (lf 7527046286976412385308) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002017000365523092) (lf 1130500272620437512) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 9740205138888510980100) (lf 3408159) (lf 7305739390291907379208) (lf 9740205138888510980100)) (node (lf 53330676293663) (lf 100064014393398) (lf 8707745998485074772004) (lf 53330676293663)) (node (lf 1400987) (lf 819742001921966110) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 936833944174329870) (lf 15101305045) (lf 15101305045))) (node (node (lf 96217938927759) (lf 3359055) (lf 747675606019473422) (lf 96217938927759)) (node (lf 15637717129) (lf 6641530507245635469328) (lf 8707800052675719594040) (lf 15637717129)) (node (lf 1026937276964839618) (lf 810743598894448686) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676933) (lf 138000520839200) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801122323) (lf 878285499884830736) (lf 7674674278363839266836) (lf 46732801122323)) (node (lf 131403384938639) (lf 702645113075236888) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 100064014860342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040902830) (lf 1130533260654116912) (lf 16040902830) (lf 16040902830)))) (node (node (node (lf 1409359877) (lf 794689) (lf 7674476113383164837896) (lf 1409359877)) (node (lf 237595) (lf 86866250981406) (lf 1071953475719790624) (lf 237595)) (node (lf 135801968320663) (lf 7084369465202851627036) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650839) (lf 1130537656016338952) (lf 16577650839) (lf 16577650839))) (node (node (lf 80396297311661228071944203) (lf 3227943) (lf 8560226073697495678984) (lf 80396297311661228071944203)) (node (lf 319523) (lf 116559171977288) (lf 9076861023945032040484) (lf 319523)) (node (lf 12953559213) (lf 918821193858514974) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 1130494775867523092) (lf 15101321375) (lf 15101321375))) (node (node (lf 44531361898505) (lf 3359067) (lf 8707610878401625505806) (lf 44531361898505)) (node (lf 15772000427) (lf 6420241635954756255760) (lf 8707800059272789360708) (lf 15772000427)) (node (lf 40136939708425) (lf 95665833705518) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 135247849324571) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525703317) (lf 954852740864573456) (lf 8707908119275567382548) (lf 117108525703317)) (node (lf 4362477585) (lf 774702707247513624) (lf 4362477585) (lf 4362477585)) (node (lf 12322920488879407054862) (lf 1008911878103760960) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 892977) (lf 1130533261190987832) (lf 892977) (lf 892977)))) (node (node (node (lf 11074183301) (lf 3260681) (lf 6124994647185017716744) (lf 11074183301)) (node (lf 103914386137229) (lf 107213927022636) (lf 1044943972181000224) (lf 103914386137229)) (node (lf 1405158271937314840) (lf 85770363273244) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 123159665344664) (lf 1130500272888872972) (lf 123159665344664) (lf 123159665344664))) (node (node (lf 81000834017446539126980612) (lf 3359031) (lf 7674512144379207122956) (lf 81000834017446539126980612)) (node (lf 15369281669) (lf 116556554731587) (lf 7305793455477668479024) (lf 15369281669)) (node (lf 12819292335) (lf 810742495758942252) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 1130537656821645332) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 82209907429036952849072136) (lf 3309929) (lf 9076734911060837531662) (lf 82209907429036952849072136)) (node (lf 95119232770189) (lf 810727102596153360) (lf 8707908146763358076998) (lf 95119232770189)) (node (lf 13758980235) (lf 7822284277342989189172) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 1062939682415673380) (lf 1925227) (lf 1925227))) (node (node (lf 30238650327059) (lf 783715955561054232) (lf 7231862349700968775702) (lf 30238650327059)) (node (lf 12148170899) (lf 864774696171208728) (lf 12148170899) (lf 12148170899)) (node (lf 5436448785) (lf 1008922873220038740) (lf 5436448785) (lf 5436448785)) (node (lf 13724936101522781798484) (lf 1130537660042870852) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 10134560903) (lf 3490065) (lf 1062924286098145288) (lf 10134560903)) (node (lf 105014031999119) (lf 107214061682734) (lf 6494001601647080685604) (lf 105014031999119)) (node (lf 12953526425) (lf 774706002158518302) (lf 12953526425) (lf 12953526425)) (node (lf 2056403) (lf 698139315632504846) (lf 2056403) (lf 2056403))) (node (node (lf 7526974222789667537028) (lf 3227973) (lf 7674737324360576057356) (lf 7526974222789667537028)) (node (lf 8486322024707295297670) (lf 13087260796) (lf 8781695110963702595632) (lf 8486322024707295297670)) (node (lf 106115490054320) (lf 94566322077740) (lf 106115490054320) (lf 106115490054320)) (node (lf 1876069) (lf 936833944711200790) (lf 1876069) (lf 1876069))) (node (node (lf 936845489248256136) (lf 3187075) (lf 882786895388737556) (lf 936845489248256136)) (node (lf 34637904994343) (lf 1008885487811231760) (lf 9003083092232709718120) (lf 34637904994343)) (node (lf 114912724082885) (lf 1008905281033994292) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 1071947981182058534) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782210711) (lf 107212585271320) (lf 8707745990788493377558) (lf 118209782210711)) (node (lf 101716973740181) (lf 963853891463200792) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995510293) (lf 138005084799003) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 1130531063778312272) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1138823) (lf 8389566573) (lf 1108015258624950299) (lf 1138823)) (node (lf 10330428900450345598984) (lf 89620667662364) (lf 1062939679260966944) (lf 10330428900450345598984)) (node (lf 65424767508519) (lf 7084333436405832597532) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232641372183) (lf 1130511267736879112) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 84122371432583) (lf 3522847) (lf 8781478916191355863048) (lf 84122371432583)) (node (lf 35736342732817) (lf 954868679756505152) (lf 8781541981979301953572) (lf 35736342732817)) (node (lf 1548349) (lf 7822284265248361283614) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 1062934733740933134) (lf 14832738461) (lf 14832738461))) (node (node (lf 711647915559436422) (lf 3539279) (lf 936826793187606542) (lf 711647915559436422)) (node (lf 15637880969) (lf 7822122127965194256400) (lf 8707908139066776682552) (lf 15637880969)) (node (lf 8412670172895966150788) (lf 8264961095818015064110) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 107762541953056) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801187861) (lf 734173610343907344) (lf 7674728321559367811092) (lf 46732801187861)) (node (lf 8781442908838841073806) (lf 6641539518842936737816) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7449747527) (lf 105561438355520) (lf 7449747527) (lf 7449747527)) (node (lf 7449976913) (lf 1130537658700693552) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 6493893499862860808200) (lf 2483134469)) (node (lf 1286299) (lf 963857187447791646) (lf 936849882931986464) (lf 1286299)) (node (lf 9076626847213796245654) (lf 819740902544556060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1130481581190922252) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 13624270987) (lf 3375405) (lf 9076734907762302648328) (lf 13624270987)) (node (lf 1400995) (lf 10939760712) (lf 9076689888258703278118) (lf 1400995)) (node (lf 12684992669) (lf 963857190132301854) (lf 12684992669) (lf 12684992669)) (node (lf 53332555735073) (lf 882790749048438804) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 18143082815497) (lf 3490139) (lf 8707655914397899292686) (lf 18143082815497)) (node (lf 26941055131685) (lf 774698305577123856) (lf 8707908145663846449220) (lf 26941055131685)) (node (lf 57729796874309) (lf 918829989951537198) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 747687708499165220) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136348821) (lf 79173159247888) (lf 9076861015148939018260) (lf 117110136348821)) (node (lf 97318524526737) (lf 783709906502271000) (lf 97318524526737) (lf 97318524526737)) (node (lf 6510223437) (lf 112158642372680) (lf 6510223437) (lf 6510223437)) (node (lf 7047094321) (lf 1130538758749208632) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 1105927) (lf 3490059) (lf 7674521149379438624776) (lf 1105927)) (node (lf 990895282651873420) (lf 107213927448620) (lf 1044949469739221024) (lf 990895282651873420)) (node (lf 12953526455) (lf 7896161312436369653788) (lf 12953526455) (lf 12953526455)) (node (lf 1007711) (lf 1130511268005314572) (lf 1007711) (lf 1007711))) (node (node (lf 112710479093899) (lf 3277113) (lf 936825693675978764) (lf 112710479093899)) (node (lf 56628540203047) (lf 116561319805012) (lf 8781532981377116962864) (lf 56628540203047)) (node (lf 35738356228129) (lf 810742499248603180) (lf 35738356228129) (lf 35738356228129)) (node (lf 1876163) (lf 738675561106538518) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059469) (lf 3424627) (lf 8781713106670514438158) (lf 114908697059469)) (node (lf 130304007577741) (lf 819734301850910736) (lf 8781713137456840015942) (lf 130304007577741)) (node (lf 44535388921869) (lf 954862082686779444) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943819) (lf 1130500274633703462) (lf 16040943819) (lf 16040943819))) (node (node (lf 84022336846697872777953286) (lf 864774695835664408) (lf 7231916392896497319958) (lf 84022336846697872777953286)) (node (lf 16308920467) (lf 864774699660869656) (lf 16308920467) (lf 16308920467)) (node (lf 15034097868) (lf 123153759043680) (lf 15034097868) (lf 15034097868)) (node (lf 16443416757) (lf 1130517868967493702) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11208351879) (lf 3162391) (lf 6493992579054663139336) (lf 11208351879)) (node (lf 999903581552459926) (lf 107214463893556) (lf 7231916400593078714404) (lf 999903581552459926)) (node (lf 1564861) (lf 774706005782396958) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 738668406630473742) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7527046286980976582788) (lf 3162439) (lf 9076734909961325903884) (lf 7527046286980976582788)) (node (lf 15637733541) (lf 6420151563962208682000) (lf 9076861030542101807152) (lf 15637733541)) (node (lf 680003) (lf 8265060173910305767468) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1062934734277804054) (lf 7047258149) (lf 7047258149))) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 1062930883167911956) (lf 82814444134824463330082835)) (node (lf 25841409253391) (lf 918813497277120528) (lf 9076897092324469669996) (lf 25841409253391)) (node (lf 130305886871693) (lf 7822284278442500816950) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 1130538757541249062) (lf 1957999) (lf 1957999))) (node (node (lf 7896026202252887867526) (lf 711654507528044572) (lf 8707754997987748134934) (lf 7896026202252887867526)) (node (lf 134702591025317) (lf 83571340443672) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879316) (lf 698136016694919176) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577896633) (lf 1098992668690514000) (lf 16577896633) (lf 16577896633)))))) (node (node (node (node (node (lf 286725) (lf 16443580601) (lf 1130533264412213352) (lf 286725)) (node (lf 13745439023113) (lf 878297595318222876) (lf 8781587010278994346006) (lf 13745439023113)) (node (lf 9002857885867424759972) (lf 7895918118056491204636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804037) (lf 1130485978969063432) (lf 14832804037) (lf 14832804037))) (node (node (lf 7305658333200028598407) (lf 3375389) (lf 7231916385199915925512) (lf 7305658333200028598407)) (node (lf 35736342749213) (lf 100060390514742) (lf 9002803831672416895012) (lf 35736342749213)) (node (lf 1564851) (lf 783713205037154334) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 792718756098211854) (lf 6510321693) (lf 6510321693))) (node (node (lf 25840603750411) (lf 3457353) (lf 9076861010750892507148) (lf 25840603750411)) (node (lf 15637880999) (lf 7822104113566684741648) (lf 9076680890955053170744) (lf 15637880999)) (node (lf 1613893) (lf 963864886579478572) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1130537656955863062) (lf 7852564517) (lf 7852564517))) (node (node (lf 14161207443) (lf 3359103) (lf 7305649324896429572116) (lf 14161207443)) (node (lf 91277957943850287122169870) (lf 79173293932560) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629957) (lf 7896125297933001785398) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735147) (lf 891809493645049904) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 1335435) (lf 1040509) (lf 1130537662861443182) (lf 1335435)) (node (lf 12416393367) (lf 774708756708950046) (lf 1071947978161569824) (lf 12416393367)) (node (lf 65424633159703) (lf 7084360458003596869660) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134471) (lf 1044920334828765192) (lf 14430134471) (lf 14430134471))) (node (node (lf 10268778629) (lf 3195173) (lf 9076680864566774104072) (lf 10268778629)) (node (lf 53330676293657) (lf 105561438314560) (lf 8781587017975575740452) (lf 53330676293657)) (node (lf 4094074925) (lf 954849988058873886) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 1130538755930636302) (lf 6510338079) (lf 6510338079))) (node (node (lf 1187857) (lf 3539285) (lf 6789140487533087719438) (lf 1187857)) (node (lf 1044936280432230536) (lf 6420178585559972954128) (lf 9003083065844430651448) (lf 1044936280432230536)) (node (lf 126458200121538) (lf 7822284274044454305838) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047274535) (lf 138002668584992) (lf 7047274535) (lf 7047274535))) (node (node (lf 83418980840616371656237060) (lf 878296495001272336) (lf 8707754996888236507156) (lf 83418980840616371656237060)) (node (lf 26941189365777) (lf 711652312329994264) (lf 26941189365777) (lf 26941189365777)) (node (lf 7449698319) (lf 918839885556187200) (lf 7449698319) (lf 7449698319)) (node (lf 909393) (lf 891813891691561016) (lf 909393) (lf 909393)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 6789068426640514777096) (lf 9463472261)) (node (lf 18143888187405) (lf 86869874860062) (lf 891820483057057824) (lf 18143888187405)) (node (lf 31339772813337) (lf 8265006121918684200988) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843415) (lf 85221546655756) (lf 1843415) (lf 1843415))) (node (node (lf 24740957888523) (lf 3408175) (lf 8781713103371979554824) (lf 24740957888523)) (node (lf 10773348927598900822020) (lf 954875284275494988) (lf 8781713119864653971494) (lf 10773348927598900822020)) (node (lf 8523341879) (lf 7084333445201925619756) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095056) (lf 1130517865612050452) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 44533509398541) (lf 3514795) (lf 8707745986390446866446) (lf 44533509398541)) (node (lf 59926672416805) (lf 783705504831881232) (lf 9003074065242245660740) (lf 59926672416805)) (node (lf 12101532526851584983048) (lf 1008901982364893230) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15503777959) (lf 891802896575283236) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822230218758660702340) (lf 702645109250031640) (lf 891795194289324054) (lf 7822230218758660702340)) (node (lf 11879686289) (lf 8264952076524132401176) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 123153624596552) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 1044942876092203076) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1543626759) (lf 3260685) (lf 738665108095631368) (lf 1543626759)) (node (lf 34636831121423) (lf 95668450951214) (lf 1071984262045827104) (lf 34636831121423)) (node (lf 12953526453) (lf 963856090486456348) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 1130531059214909452) (lf 2056413) (lf 2056413))) (node (node (lf 112710479126669) (lf 3506491) (lf 7305649320498383061004) (lf 112710479126669)) (node (lf 12282355879) (lf 123156242071648) (lf 8781541988576371720240) (lf 12282355879)) (node (lf 4362477601) (lf 7527136367765052981292) (lf 4362477601) (lf 4362477601)) (node (lf 1892515) (lf 1130500273559961622) (lf 1892515) (lf 1892515))) (node (node (lf 114908697043081) (lf 3162487) (lf 7305586274501646270484) (lf 114908697043081)) (node (lf 8707709976289488486564) (lf 7822284257551779889168) (lf 9003056057440805912656) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 7822338320538517733428) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389500973) (lf 1130512369261789222) (lf 8389500973) (lf 8389500973))) (node (node (lf 100615582834835) (lf 918823944382414872) (lf 7231952421693516349462) (lf 100615582834835)) (node (lf 64324987412517) (lf 83571205799960) (lf 64324987412517) (lf 64324987412517)) (node (lf 7718232147) (lf 90170356359204) (lf 7718232147) (lf 7718232147)) (node (lf 13798732086116386390102) (lf 1071965573368102982) (lf 13798732086116386390102) (lf 13798732086116386390102))))) (node (node (node (node (lf 548871) (lf 2056315) (lf 1130537662458789992) (lf 548871)) (node (lf 31337759301641) (lf 107212853280796) (lf 8781695096670051434518) (lf 31337759301641)) (node (lf 9002857885867424645268) (lf 6641602571436743295004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416725) (lf 747682759421771784) (lf 16443416725) (lf 16443416725))) (node (node (lf 40133852274697) (lf 3490077) (lf 8707655911099364409352) (lf 40133852274697)) (node (lf 53328528793625) (lf 100063880175670) (lf 7305793448880598712356) (lf 53328528793625)) (node (lf 1466539) (lf 819741998432305182) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 882790748645785614) (lf 8389369933) (lf 8389369933))) (node (node (lf 96216999387275) (lf 3457357) (lf 6051207674188580175886) (lf 96216999387275)) (node (lf 15637815461) (lf 5829873768000938803216) (lf 8781541992974418231352) (lf 15637815461)) (node (lf 97926681115941660810297348) (lf 94566456721452) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 91269867290656) (lf 15638241477) (lf 15638241477))) (node (node (lf 15944596496403) (lf 3506559) (lf 8707655917696434176020) (lf 15944596496403)) (node (lf 105015240155279) (lf 7084252369413516525592) (lf 105015240155279) (lf 105015240155279)) (node (lf 8117504253868195217548) (lf 963870384271835190) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877742) (lf 1044931880975925296) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 7158066364012550996100) (lf 1040449) (lf 630578716770140168) (lf 7158066364012550996100)) (node (lf 12416393353) (lf 819741998096760862) (lf 936845484885409824) (lf 12416393353)) (node (lf 135802102669463) (lf 7896017197248293535772) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038103) (lf 1071941932593037320) (lf 14967038103) (lf 14967038103))) (node (node (lf 1006739467) (lf 3326245) (lf 8781541966586139164680) (lf 1006739467)) (node (lf 87046201075363972919820304) (lf 107215269642304) (lf 8781695104366632828964) (lf 87046201075363972919820304)) (node (lf 8389107757) (lf 86869874901022) (lf 8389107757) (lf 8389107757)) (node (lf 778271) (lf 137998641659924) (lf 778271) (lf 778271))) (node (node (lf 44531361898509) (lf 3473751) (lf 8560027918612425900046) (lf 44531361898509)) (node (lf 7181000715) (lf 8264852992934283558928) (lf 9002902928456405270596) (lf 7181000715)) (node (lf 1035945575395639430) (lf 864786794422992942) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 138004547862560) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525670547) (lf 878307490117713936) (lf 8707800032884510294036) (lf 117108525670547)) (node (lf 35737416605713) (lf 7527046284777389129752) (lf 35737416605713) (lf 35737416605713)) (node (lf 12322920488879407054918) (lf 963875881695756352) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7315726417) (lf 1044936279022436408) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 10000375941) (lf 3178761) (lf 8559955857719852957704) (lf 10000375941)) (node (lf 85837127663781805736280084) (lf 810742501865848876) (lf 1071964470836232224) (lf 85837127663781805736280084)) (node (lf 1405158271937331252) (lf 954848888547246108) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101239449) (lf 747682759690207244) (lf 15101239449) (lf 15101239449))) (node (node (lf 42334217805837) (lf 3211569) (lf 639588115048153100) (lf 42334217805837)) (node (lf 15369347237) (lf 112158642372675) (lf 7674674293757002055728) (lf 15369347237)) (node (lf 12953575607) (lf 8264925065921484406828) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 1130533258775068692) (lf 827427) (lf 827427))) (node (node (lf 44533509529617) (lf 3178857) (lf 9076689875064563744782) (lf 44533509529617)) (node (lf 90671650296583557193433100) (lf 783705508455759888) (lf 8781587036667273412678) (lf 90671650296583557193433100)) (node (lf 5167996939) (lf 819754096549871668) (lf 5167996939) (lf 5167996939)) (node (lf 1621353597059760200) (lf 936838890701586468) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 30238650343447) (lf 774708756306296856) (lf 1071939182068498454) (lf 30238650343447)) (node (lf 1466419) (lf 819738699897421848) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 1008918475173527628) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 1071964473856475204) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4764917767) (lf 3375377) (lf 891787497707929608) (lf 4764917767)) (node (lf 86441664369572614550798358) (lf 1008913530592428078) (lf 1108015258624950304) (lf 86441664369572614550798358)) (node (lf 12416622745) (lf 85770363699228) (lf 12416622745) (lf 12416622745)) (node (lf 2056415) (lf 1130537656284774412) (lf 2056415) (lf 2056415))) (node (node (lf 112711552835717) (lf 3547567) (lf 8781442889593360089100) (lf 112711552835717)) (node (lf 15503646887) (lf 123158389571680) (lf 8781587024572645507120) (lf 15503646887)) (node (lf 106115624304824) (lf 918828887084433452) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 1130511268676403222) (lf 1990851) (lf 1990851))) (node (node (lf 936828446616682632) (lf 3309943) (lf 8781325800401094754324) (lf 936828446616682632)) (node (lf 8707709976289488437388) (lf 918813493921644560) (lf 9076897076931306881104) (lf 8707709976289488437388)) (node (lf 100344237589254090412032012) (lf 954862085371232308) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 1130531060959739942) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118208171532435) (lf 954846689523949592) (lf 7305793441184017317910) (lf 118208171532435)) (node (lf 64325255864357) (lf 8265096191712208519192) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 114359612170320) (lf 1744981) (lf 1744981)) (node (lf 13798732086115580952630) (lf 1107994370387132486) (lf 13798732086115580952630) (lf 13798732086115580952630))))) (node (node (node (node (lf 1204357) (lf 1007723) (lf 1130534364192292972) (lf 1204357)) (node (lf 31338296188937) (lf 954870333855924252) (lf 792723697592205344) (lf 31338296188937)) (node (lf 34638441930791) (lf 8264916049926136627228) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 828747552714588168) (lf 1761367) (lf 1761367))) (node (node (lf 9740205143286557491204) (lf 3440927) (lf 7674674271766769500168) (lf 9740205143286557491204)) (node (lf 18143888220177) (lf 107214598553654) (lf 7674737337554715590692) (lf 18143888220177)) (node (lf 2056363) (lf 819742002056183838) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 1130517865209397262) (lf 15101305037) (lf 15101305037))) (node (node (lf 96217938911371) (lf 3408207) (lf 792711602964267022) (lf 96217938911371)) (node (lf 12416589961) (lf 6715317483540607893520) (lf 8781587028970692018232) (lf 12416589961)) (node (lf 954875284410613892) (lf 7084369475098456277038) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676901) (lf 101165472088096) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004497941) (lf 734172510832263184) (lf 8707691946493453205524) (lf 29139004497941)) (node (lf 131404458745999) (lf 702645113209454616) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898083468) (lf 918839882200711232) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 1071953478740197424) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 8559919828922833928200) (lf 2483101701)) (node (lf 253979) (lf 918821190502998046) (lf 1107982273275625504) (lf 253979)) (node (lf 7010591510958326464662) (lf 7822239228152575868956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 1107970729612066824) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 9597722763) (lf 3260711) (lf 8707800026287440527368) (lf 9597722763)) (node (lf 352291) (lf 116561319460936) (lf 8707745999584586399782) (lf 352291)) (node (lf 12953559197) (lf 954849990743326750) (lf 12953559197) (lf 12953559197)) (node (lf 14967038111) (lf 792718756500865044) (lf 14967038111) (lf 14967038111))) (node (node (lf 26940249612303) (lf 3391835) (lf 7231916388498450808846) (lf 26940249612303)) (node (lf 11745452171) (lf 6641602564839673528336) (lf 8781587035567761784900) (lf 11745452171)) (node (lf 57729796874311) (lf 95665967923246) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 135250333057056) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108257235077) (lf 963859940119330832) (lf 8781695095570539806740) (lf 117108257235077)) (node (lf 11215908654132681342992) (lf 7084333434206809341976) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12322920488879407022094) (lf 105561572999232) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7315529777) (lf 1071957876786708536) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 13221666949) (lf 3293449) (lf 6789077433839769534472) (lf 13221666949)) (node (lf 846763051944411276) (lf 918828892922937388) (lf 1062958370958917664) (lf 846763051944411276)) (node (lf 106115288719541) (lf 7822338307344378200092) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 828747552983023628) (lf 778333) (lf 778333))) (node (node (lf 81000834017453136398098436) (lf 3506487) (lf 738667307118886924) (lf 81000834017453136398098436)) (node (lf 99517413499013) (lf 116561319788628) (lf 7674728336952530599984) (lf 99517413499013)) (node (lf 12819292319) (lf 7527082324569524437036) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 1130538756333289492) (lf 1892581) (lf 1892581))) (node (node (lf 82209907429036952849055752) (lf 3342697) (lf 8707908115977032499214) (lf 82209907429036952849055752)) (node (lf 97318390243469) (lf 7527082309176361648144) (lf 8781695123058330501190) (lf 97318390243469)) (node (lf 1053954476615417994) (lf 864790092823658548) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 1130533259848810532) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830836371475) (lf 810737553325326360) (lf 7305649325995941199894) (lf 47830836371475)) (node (lf 16308936883) (lf 7822284261949826400280) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 116556689277012) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724904574675183108148) (lf 1107993270875504708) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11208302727) (lf 3522835) (lf 1071931485487104008) (lf 11208302727)) (node (lf 122606218043535) (lf 864790088998453300) (lf 7305658340891777351716) (lf 122606218043535)) (node (lf 1515673) (lf 7527046288075924013086) (lf 1515673) (lf 1515673)) (node (lf 1728667) (lf 1130484879860072462) (lf 1728667) (lf 1728667))) (node (node (lf 7527046280383705464964) (lf 3260741) (lf 8707754992490189996044) (lf 7527046280383705464964)) (node (lf 11879637157) (lf 5756068777307456864272) (lf 9003056039848619868208) (lf 11879637157)) (node (lf 565315) (lf 94566456295468) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1130517865746268182) (lf 7315726437) (lf 7315726437))) (node (node (lf 936845489248239752) (lf 3219847) (lf 891794094777696276) (lf 936845489248239752)) (node (lf 26941189316623) (lf 79173159288848) (lf 9076870068527682142312) (lf 26941189316623)) (node (lf 130306155323595) (lf 98964503232564) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307833036972) (lf 1130534359494672422) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 6715326495144419672198) (lf 89620399243288) (lf 9076680872263355498518) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 963853891597418520) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 135250333098102) (lf 64327135043605) (lf 64327135043605)) (node (lf 1112522164304265398) (lf 1062963871671484496) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1204359) (lf 8389566557) (lf 1108015261108060268) (lf 1204359)) (node (lf 84122774184073) (lf 85770229014556) (lf 1107975676205760544) (lf 84122774184073)) (node (lf 65424767508503) (lf 7822203199355556839452) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 891797947497889800) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 9731907719) (lf 3178785) (lf 7305793433487435923464) (lf 9731907719)) (node (lf 53328528777233) (lf 954870336271843392) (lf 9002902910864219226148) (lf 53328528777233)) (node (lf 4362575925) (lf 7896071241543333707806) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1071941932995690510) (lf 1826911) (lf 1826911))) (node (node (lf 783705509597364358) (lf 3375445) (lf 1071934784021987342) (lf 783705509597364358)) (node (lf 828759099600830600) (lf 8264843985735028801552) (lf 9076843020541638803512) (lf 828759099600830600)) (node (lf 1630279) (lf 819750798014988334) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 138001863180320) (lf 1892455) (lf 1892455))) (node (node (lf 83417800140907063963435012) (lf 711647910458277904) (lf 8560172037099036901396) (lf 83417800140907063963435012)) (node (lf 8781505959783715651726) (lf 6715326495137909162008) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436399631) (lf 105561572573248) (lf 5436399631) (lf 5436399631)) (node (lf 7449976881) (lf 1107982275759226928) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 4630618117) (lf 3227907) (lf 8559928836122088685576) (lf 4630618117)) (node (lf 1302683) (lf 89620801880094) (lf 1044936275599491104) (lf 1302683)) (node (lf 9076653869361651826838) (lf 864776895194464284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 698139315498287116) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 7453250302387237781643) (lf 3391789) (lf 8707908112678497615880) (lf 7453250302387237781643)) (node (lf 1466531) (lf 8322089027) (lf 8707800042780114944038) (lf 1466531)) (node (lf 1564735) (lf 1008893186271871006) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 1130511268542185492) (lf 6510223393) (lf 6510223393))) (node (node (lf 26939175837705) (lf 3539291) (lf 8781442890692871716878) (lf 26939175837705)) (node (lf 24741897609229) (lf 7527046280379342618640) (lf 8781695121958818873412) (lf 24741897609229)) (node (lf 44535120437257) (lf 954858786836348974) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 792723704772952100) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283269) (lf 89619862372368) (lf 747680004065984534) (lf 117110136283269)) (node (lf 12953460911) (lf 6715425574329711493144) (lf 12953460911) (lf 12953460911)) (node (lf 663629) (lf 116556554731592) (lf 663629) (lf 663629)) (node (lf 663601) (lf 891820488761327684) (lf 663601) (lf 663601)))) (node (node (node (lf 1006706695) (lf 3522827) (lf 8559964864919107715080) (lf 1006706695)) (node (lf 8117414155484147122316) (lf 94568939765804) (lf 1062963868517138464) (lf 8117414155484147122316)) (node (lf 106115288719513) (lf 8265096193911231774748) (lf 106115288719513) (lf 106115288719513)) (node (lf 614427) (lf 891797947766325260) (lf 614427) (lf 614427))) (node (node (lf 86321394720901) (lf 3309881) (lf 1062926485121400844) (lf 86321394720901)) (node (lf 10846928735012479320070) (lf 117656066375747) (lf 9076680886557006659632) (lf 10846928735012479320070)) (node (lf 35738221944865) (lf 7084369473998944649260) (lf 35738221944865) (lf 35738221944865)) (node (lf 1876131) (lf 1130493676490096662) (lf 1876131) (lf 1876131))) (node (node (lf 97316511015049) (lf 3539315) (lf 9076861011850404134926) (lf 97316511015049)) (node (lf 103915460010125) (lf 7822239221555506102288) (lf 9076861042636729712710) (lf 103915460010125)) (node (lf 42336231399437) (lf 963869282075738164) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 1130504672680280102) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84023517438318590189256710) (lf 878307490654584856) (lf 7305703369191469744150) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 864774699795087384) (lf 1482805) (lf 1482805)) (node (lf 14027423888) (lf 137997836312584) (lf 14027423888) (lf 14027423888)) (node (lf 1103514964915290292) (lf 1044943975603830854) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13355835527) (lf 3277079) (lf 7674584199774221926408) (lf 13355835527)) (node (lf 999903581552459918) (lf 954862087988478004) (lf 7305703376888051138596) (lf 999903581552459918)) (node (lf 1548467) (lf 7084333437505344225310) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 738675560569667598) (lf 1810525) (lf 1810525))) (node (node (lf 1171471) (lf 3211591) (lf 8707908114877520871436) (lf 1171471)) (node (lf 12416589991) (lf 6641512492847125954576) (lf 7305793459875714990136) (lf 12416589991)) (node (lf 1614019) (lf 918828890305691692) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 1130533258909286422) (lf 7852630117) (lf 7852630117))) (node (node (lf 10134659219) (lf 3441021) (lf 1071938082556870676) (lf 10134659219)) (node (lf 34637770711055) (lf 963849493416689680) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301381) (lf 864791192335286326) (lf 121510062301381) (lf 121510062301381)) (node (lf 909419) (lf 828759098861748272) (lf 909419) (lf 909419))) (node (node (lf 7896026205551489900678) (lf 878288799225069596) (lf 8781541974282720559126) (lf 7896026205551489900678)) (node (lf 134702591025301) (lf 6420178592157042720796) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916741) (lf 1130481580922486792) (lf 14295916741) (lf 14295916741)) (node (lf 2023657) (lf 1130537660848177232) (lf 2023657) (lf 2023657)))))) (node (node (node (node (node (lf 90119) (lf 2007225) (lf 1071984265065775208) (lf 90119)) (node (lf 31337759301653) (lf 864776894858919964) (lf 9002947939163911618582) (lf 31337759301653)) (node (lf 9002857885867424759956) (lf 8264852999531353325596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832803989) (lf 85221278220296) (lf 14832803989) (lf 14832803989))) (node (node (lf 1122313) (lf 3391773) (lf 7305703361494888349704) (lf 1122313)) (node (lf 53328528793629) (lf 107214598111286) (lf 9076590807967389319204) (lf 53328528793629)) (node (lf 1564843) (lf 7084360459103108497438) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1130500273023090702) (lf 6241820749) (lf 6241820749))) (node (node (lf 3154370575) (lf 3375437) (lf 666610812324053006) (lf 3154370575)) (node (lf 15637733513) (lf 7895891089861657165840) (lf 7674737348549831868472) (lf 15637733513)) (node (lf 46734412161093) (lf 963864886713696300) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1107970730551590934) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161436819) (lf 3383707) (lf 7674584206371291693076) (lf 14161436819)) (node (lf 97318524510375) (lf 5829873772398985314328) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 918834387998048310) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960495) (lf 1130512369932877872) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 1597579) (lf 8523849825) (lf 1108016360619688046) (lf 1597579)) (node (lf 101715094446217) (lf 878296495940796446) (lf 1107976775717404704) (lf 101715094446217)) (node (lf 93696104730989123407855638) (lf 810733699665920028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650899) (lf 1130531058946473992) (lf 16577650899) (lf 16577650899))) (node (node (lf 10268844169) (lf 3227941) (lf 7674737322161552801800) (lf 10268844169)) (node (lf 53330676293649) (lf 107215269625920) (lf 9002947946860493013028) (lf 53330676293649)) (node (lf 4094074909) (lf 963857187447832606) (lf 4094074909) (lf 4094074909)) (node (lf 778327) (lf 698140415546802196) (lf 778327) (lf 778327))) (node (node (lf 9346855575561) (lf 3359063) (lf 7231862345302922264590) (lf 9346855575561)) (node (lf 1044936280432214152) (lf 6715326490739862650896) (lf 7674737355146901635140) (lf 1044936280432214152)) (node (lf 117661100425350) (lf 7896071250339426730030) (lf 117661100425350) (lf 117661100425350)) (node (lf 7986864231) (lf 127553751547936) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516071190675) (lf 783715955024183312) (lf 8781541973183208931348) (lf 99516071190675)) (node (lf 3288719405) (lf 711652312464211992) (lf 3288719405) (lf 3288719405)) (node (lf 7449862215) (lf 7896161332227578953792) (lf 7449862215) (lf 7449862215)) (node (lf 909361) (lf 1130512370469748792) (lf 909361) (lf 909361)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 7231790284410349322248) (lf 10000343173)) (node (lf 33537319477261) (lf 107212987940894) (lf 936856480001851424) (lf 33537319477261)) (node (lf 35737953558553) (lf 864776898684125212) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101255833) (lf 137998104789004) (lf 15101255833) (lf 15101255833))) (node (node (lf 24740957921293) (lf 3457327) (lf 9003074032256896827400) (lf 24740957921293)) (node (lf 88255274414894044026257412) (lf 963882483530252364) (lf 9076861025044543668262) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 783720897994670124) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 1044920335634071572) (lf 843877) (lf 843877))) (node (node (lf 26940249612297) (lf 3162467) (lf 7674737325460087685134) (lf 26940249612297)) (node (lf 59926672416781) (lf 7527055287578597376016) (lf 9076861041537218084932) (lf 59926672416781)) (node (lf 12101532530700077006856) (lf 1008901982499110958) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9076870068535266164902) (lf 1130512369127571492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957683957892) (lf 878287699444989976) (lf 936831191234117654) (lf 7822230220957683957892)) (node (lf 106114751766673) (lf 810731504132325400) (lf 106114751766673) (lf 106114751766673)) (node (lf 794705) (lf 123153758814280) (lf 794705) (lf 794705)) (node (lf 16577880275) (lf 1130531062973005892) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2617368583) (lf 3293453) (lf 792708304429383688) (lf 2617368583)) (node (lf 34636696838159) (lf 95662344003630) (lf 1108013059601661984) (lf 34636696838159)) (node (lf 106115288703129) (lf 963856090620674076) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 1062934733606715404) (lf 1810587) (lf 1810587))) (node (node (lf 112711552868493) (lf 3522875) (lf 7674584201973245181964) (lf 112711552868493)) (node (lf 11745419399) (lf 123153624596547) (lf 9076689893756261417008) (lf 11745419399)) (node (lf 96716463925156082222497824) (lf 8265006130714777223212) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990891) (lf 828747553654112278) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559501) (lf 3211639) (lf 7674521155976508391444) (lf 114910844559501)) (node (lf 8707655931444491223180) (lf 8265006115321614434320) (lf 9076843033735778336848) (lf 8707655931444491223180)) (node (lf 51132458639373) (lf 918833288352202804) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315497005) (lf 936839992360697894) (lf 7315497005) (lf 7315497005))) (node (node (lf 100615985504407) (lf 918817891968114712) (lf 7305739397988488773654) (lf 100615985504407)) (node (lf 33538930286629) (lf 83571340017688) (lf 33538930286629) (lf 33538930286629)) (node (lf 16309215443) (lf 137999849668635) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386390070) (lf 1130534361642156102) (lf 13798732086116386390070) (lf 13798732086116386390070))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1024123) (lf 1108013062084804712) (lf 77978150488493595035746308)) (node (lf 18143619751945) (lf 918820090991370268) (lf 9076843001849941131286) (lf 18143619751945)) (node (lf 1499191) (lf 7084324429206577840156) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1130494775062216712) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 9739988966106397196292) (lf 3522845) (lf 8781442887394336833544) (lf 9739988966106397196292)) (node (lf 35736342749201) (lf 107214598537270) (lf 7674728330355460833316) (lf 35736342749201)) (node (lf 1466523) (lf 7527091324072197799966) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 1130511268139532302) (lf 6241755165) (lf 6241755165))) (node (node (lf 87420906365063) (lf 3490125) (lf 8781325797102559870990) (lf 87420906365063)) (node (lf 12416491657) (lf 6346382602065745772560) (lf 9076689898154307928120) (lf 12416491657)) (node (lf 97926681115943859833552900) (lf 7084360467899201519662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 137999849668640) (lf 15638241445) (lf 15638241445))) (node (node (lf 29138736029715) (lf 3539327) (lf 7231952420594004721684) (lf 29138736029715)) (node (lf 131403519221903) (lf 702645109585575960) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 1008906380411404342) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 1130531061630828592) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1089541) (lf 1024097) (lf 6493884492663606050824) (lf 1089541)) (node (lf 828746454143238280) (lf 864777994370547742) (lf 1044931877552914464) (lf 828746454143238280)) (node (lf 105015642742935) (lf 8264952078723155656732) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650887) (lf 1130534357481406472) (lf 16577650887) (lf 16577650887))) (node (node (lf 2885787659) (lf 3162407) (lf 9002902895471056437256) (lf 2885787659)) (node (lf 87046201075363972919787536) (lf 112155286896675) (lf 9076843009546522525732) (lf 87046201075363972919787536)) (node (lf 8389107741) (lf 7896125284738862252062) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 738675560972320788) (lf 8523603999) (lf 8523603999))) (node (node (lf 18143082831881) (lf 3490135) (lf 8781388847497343172622) (lf 18143082831881)) (node (lf 11745468587) (lf 711647914283483152) (lf 9076689904751377694788) (lf 11745468587)) (node (lf 44535120453701) (lf 963865983540854830) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 130852286480416) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321931657349) (lf 89619861930000) (lf 9002947938064399990804) (lf 86321931657349)) (node (lf 4362477613) (lf 8264916047727113371672) (lf 4362477613) (lf 4362477613)) (node (lf 12322848423588385046542) (lf 963875881829974080) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7315726385) (lf 1130531062167699512) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 11074117765) (lf 3211529) (lf 8707529810309797806088) (lf 11074117765)) (node (lf 85837127663781805736280076) (lf 878307491996762156) (lf 1107993268392067104) (lf 85837127663781805736280076)) (node (lf 1405154423445291032) (lf 1008892084880998428) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1745049) (lf 1130494775330652172) (lf 1745049) (lf 1745049))) (node (node (lf 80999653353768227677749252) (lf 3244337) (lf 6051171644292049518604) (lf 80999653353768227677749252)) (node (lf 12148056197) (lf 112163273293900) (lf 8707691961886615994416) (lf 12148056197)) (node (lf 12953575599) (lf 783720901484331052) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 1071941933398343700) (lf 942183) (lf 942183))) (node (node (lf 82208726765350394861289480) (lf 3211625) (lf 8560226076996030562318) (lf 82208726765350394861289480)) (node (lf 90673421238059478307651620) (lf 6715425569931664982032) (lf 9002947965552190685254) (lf 90673421238059478307651620)) (node (lf 614411) (lf 819754096684089396) (lf 614411) (lf 614411)) (node (lf 1908967) (lf 1130517866685792292) (lf 1908967) (lf 1908967))) (node (node (lf 47830836387863) (lf 878296495538143256) (lf 1107967979624333334) (lf 47830836387863)) (node (lf 3691421747) (lf 819738703387082776) (lf 3691421747) (lf 3691421747)) (node (lf 44535388905489) (lf 112158642765900) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329415221) (lf 1130534361507938372) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 4765048839) (lf 3408145) (lf 936823494652723208) (lf 4765048839)) (node (lf 86441664369572614550798350) (lf 95668451377198) (lf 1108016358136594464) (lf 86441664369572614550798350)) (node (lf 12953526425) (lf 6641602572536254922782) (lf 12953526425) (lf 12953526425)) (node (lf 1826971) (lf 1107970729880502284) (lf 1826971) (lf 1826971))) (node (node (lf 112711552966797) (lf 3178821) (lf 7305739392490930634764) (lf 112711552966797)) (node (lf 15503515783) (lf 10939777148) (lf 9076734929752535203888) (lf 15503515783)) (node (lf 106115624304816) (lf 963864884029227052) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990819) (lf 891797948437413910) (lf 1990819) (lf 1990819))) (node (node (lf 7674638247921714299016) (lf 3342711) (lf 792714901499150356) (lf 7674638247921714299016)) (node (lf 1433647) (lf 954842291477479440) (lf 8781713156148537688168) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 954862085505450036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307833233612) (lf 1062940781927301158) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 118209782145171) (lf 963877532842246168) (lf 7674728322658879438870) (lf 118209782145171)) (node (lf 64325255864341) (lf 954846692208443416) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 129752774959212) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 1130538759688732742) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1335429) (lf 2056435) (lf 1099008061853302892) (lf 1335429)) (node (lf 10330320810210796666888) (lf 963856087936163868) (lf 891802890870751264) (lf 10330320810210796666888)) (node (lf 65425170178103) (lf 774704906136551452) (lf 65425170178103) (lf 65425170178103)) (node (lf 47834326425623) (lf 1130504670667014152) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 9740205143287027277830) (lf 3473695) (lf 8560117987306438590472) (lf 9740205143287027277830)) (node (lf 35736342732825) (lf 107215269199936) (lf 8560181053094384680996) (lf 35736342732825)) (node (lf 2056347) (lf 864777994706092062) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 1044920335231418382) (lf 15101304989) (lf 15101304989))) (node (node (lf 96217938911367) (lf 3440975) (lf 828740400520101902) (lf 96217938911367)) (node (lf 15637881009) (lf 7084252365015470014480) (lf 9002947957855609290808) (lf 15637881009)) (node (lf 1026932878448541828) (lf 819750794525327406) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 101163324604448) (lf 16443547845) (lf 16443547845))) (node (node (lf 46731190542357) (lf 702640711203520528) (lf 8781478922788425629716) (lf 46731190542357)) (node (lf 7010555477762724118670) (lf 6346391613663047041048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436432455) (lf 963875879145504832) (lf 5436432455) (lf 5436432455)) (node (lf 7449976937) (lf 1130534360165761072) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 639585916024897544) (lf 4630585349)) (node (lf 221203) (lf 918841536971112478) (lf 882806686598234144) (lf 221203)) (node (lf 9076653869361651925158) (lf 7896026204447548293148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 1130538755527983112) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 13624254603) (lf 3309863) (lf 8781587002582412951560) (lf 13624254603)) (node (lf 1351843) (lf 117653516124227) (lf 8707755006783841157158) (lf 1351843)) (node (lf 12685058221) (lf 954849990877544478) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 1130500273425743892) (lf 1843297) (lf 1843297))) (node (node (lf 44532435656719) (lf 3440987) (lf 7305703364793423233038) (lf 44532435656719)) (node (lf 15772016811) (lf 6715389541134645952528) (lf 9002947964452679057476) (lf 15772016811)) (node (lf 44535120453641) (lf 7822338317239982850094) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 135248185573408) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339626117) (lf 1008895936393117712) (lf 9076843000750429503508) (lf 99516339626117)) (node (lf 11879702701) (lf 783709902878392344) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 1008918473160097864) (lf 1712209) (lf 1712209)) (node (lf 860241) (lf 1130534360702631992) (lf 860241) (lf 860241)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 7231799291609604079624) (lf 13221798021)) (node (lf 990878240020267148) (lf 918841537910636588) (lf 1071965570347876384) (lf 990878240020267148)) (node (lf 12416639157) (lf 918820094212669468) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 1130504670935449612) (lf 761931) (lf 761931))) (node (node (lf 86321394720907) (lf 3178809) (lf 792710503452639244) (lf 86321394720907)) (node (lf 8412526040113556504708) (lf 116559172321364) (lf 8560172052492199690288) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 7822230229749414133804) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 85222217744406) (lf 1925349) (lf 1925349))) (node (node (lf 79724190736521) (lf 3285391) (lf 8781695092272004923406) (lf 79724190736521)) (node (lf 130304007577765) (lf 7822230214356251344912) (lf 9003056051943247773766) (lf 130304007577765)) (node (lf 1679437) (lf 864790092957876276) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1071946881670430756) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832446984211) (lf 810731500307120152) (lf 7674584207470803320854) (lf 47832446984211)) (node (lf 12282388627) (lf 7896071238244798824472) (lf 12282388627) (lf 12282388627)) (node (lf 5436416017) (lf 1008923972597448790) (lf 5436416017) (lf 5436416017)) (node (lf 16443662517) (lf 1130538759554515012) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13355786375) (lf 3195157) (lf 1098953083653980168) (lf 13355786375)) (node (lf 855771350710796430) (lf 98966985834548) (lf 7674593222366639472676) (lf 855771350710796430)) (node (lf 499755) (lf 8264916051025648255006) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 698140415144149006) (lf 2056395) (lf 2056395))) (node (node (lf 7527046286980976582794) (lf 3293509) (lf 9076689873965052117004) (lf 7527046286980976582794)) (node (lf 12416508069) (lf 5829855753602429288464) (lf 9076843016143592292400) (lf 12416508069)) (node (lf 581699) (lf 7822338316140471222316) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1044920335768289302) (lf 7852597349) (lf 7852597349))) (node (node (lf 1204243) (lf 3375485) (lf 936830091722489876) (lf 1204243)) (node (lf 61026184060967) (lf 79173293506576) (lf 9076897090125446414440) (lf 61026184060967)) (node (lf 114912724082829) (lf 864791188845625398) (lf 114912724082829) (lf 114912724082829)) (node (lf 1067481769849749676) (lf 1130537658029604902) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7895918115861830975622) (lf 83571339976728) (lf 7674737329858134196246) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 1008889887736987672) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879364) (lf 698134917183275016) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577896681) (lf 1071971070926241872) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1335431) (lf 114852565098911132447113276) (lf 1108015258960576620) (lf 1335431)) (node (lf 101715094462613) (lf 107212853706780) (lf 792724797103849504) (lf 101715094462613)) (node (lf 30239992635415) (lf 8264925057125391384604) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672326) (lf 1130512367248523272) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 10268778631) (lf 3244321) (lf 7674728314962298044424) (lf 10268778631)) (node (lf 53330676293661) (lf 963875879145463872) (lf 9076689887159191650340) (lf 53330676293661)) (node (lf 4362575917) (lf 8265006123018195828766) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1130534357884059662) (lf 6510338135) (lf 6510338135))) (node (node (lf 783713206245908618) (lf 3391829) (lf 1107963581577822222) (lf 783713206245908618)) (node (lf 1044936280432230564) (lf 702640715028725776) (lf 8781713129760258621496) (lf 1044936280432230564)) (node (lf 5839069255) (lf 819750798149206062) (lf 5839069255) (lf 5839069255)) (node (lf 7449944167) (lf 108862053597216) (lf 7449944167) (lf 7449944167))) (node (node (lf 83418980732527781374738436) (lf 878288798419763216) (lf 9076680871163843870740) (lf 83418980732527781374738436)) (node (lf 8781505959783715618958) (lf 7084261376612771282968) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449747471) (lf 7822338327135587500096) (lf 7449747471) (lf 7449747471)) (node (lf 909417) (lf 1130538758212337712) (lf 909417) (lf 909417)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 8781289765007005958152) (lf 2483200005)) (node (lf 1269907) (lf 86869740642334) (lf 1062950674377408544) (lf 1269907)) (node (lf 9076653868811560468630) (lf 7527136358968959959068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101255893) (lf 1130484879725854732) (lf 15101255893) (lf 15101255893))) (node (node (lf 1155085) (lf 3457325) (lf 8781695088973470040072) (lf 1155085)) (node (lf 1351717) (lf 13087244360) (lf 9076734924254977064998) (lf 1351717)) (node (lf 4362592287) (lf 1008893186406088734) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600452128) (lf 891797948303196180) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 44531361882121) (lf 3318163) (lf 8707691943194918322190) (lf 44531361882121)) (node (lf 59926403964965) (lf 7822194185559232315408) (lf 9003056050843736145988) (lf 59926403964965)) (node (lf 57729259970569) (lf 954858786970566702) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1130500274499485732) (lf 16040911015) (lf 16040911015))) (node (node (lf 6641530511650192507012) (lf 79173293465616) (lf 792716001010778134) (lf 6641530511650192507012)) (node (lf 11879702673) (lf 7084360455804573614104) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 116556688949320) (lf 5436448785) (lf 5436448785)) (node (lf 7986913395) (lf 1130512371275055172) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1543577607) (lf 3178765) (lf 8707538817509052563464) (lf 1543577607)) (node (lf 1302559) (lf 864786796906020910) (lf 1071971067906097184) (lf 1302559)) (node (lf 12953526455) (lf 954848891231698972) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 1130512367516958732) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95117487743109) (lf 3359035) (lf 1071933684510359564) (lf 95117487743109)) (node (lf 10847144912193109418018) (lf 117660831416406) (lf 7674737344151785357360) (lf 10847144912193109418018)) (node (lf 35737953509409) (lf 819749695013699628) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925351) (lf 747682760361295894) (lf 1925351) (lf 1925351))) (node (node (lf 114908697059465) (lf 3195253) (lf 675621310113693716) (lf 114908697059465)) (node (lf 130303739076749) (lf 819734305340571664) (lf 9076897071433748742214) (lf 130303739076749)) (node (lf 51132727140421) (lf 1008905279020531764) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 882796796832153638) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546408279848181778) (lf 89620398800920) (lf 7674638250666331865110) (lf 84023517546408279848181778)) (node (lf 31339638579237) (lf 954846689523990552) (lf 31339638579237) (lf 31339638579237)) (node (lf 15034097808) (lf 85221547401228) (lf 15034097808) (lf 15034097808)) (node (lf 2023543) (lf 1130531063107223622) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208417415) (lf 3293463) (lf 8560027915313891016712) (lf 11208417415)) (node (lf 8191210140077751713934) (lf 864791188510081078) (lf 7674638258362913259556) (lf 8191210140077751713934)) (node (lf 1548459) (lf 783713201413275678) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 738668412469018638) (lf 6510321749) (lf 6510321749))) (node (node (lf 25840603766799) (lf 3293511) (lf 8781695091172493295628) (lf 25840603766799)) (node (lf 11879637129) (lf 6715299469142098378768) (lf 7674728341350577111096) (lf 11879637129)) (node (lf 1630403) (lf 918828890439909420) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1071941933532561430) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013707411) (lf 3473789) (lf 1098959680723746836) (lf 12013707411)) (node (lf 61026049777679) (lf 963849493550907408) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 963870381587365942) (lf 130306155323589) (lf 130306155323589)) (node (lf 1040495) (lf 1130504673351368752) (lf 1040495) (lf 1040495))) (node (node (lf 7896026205551422750854) (lf 774708756574732316) (lf 9076689879462610255894) (lf 7896026205551422750854)) (node (lf 103915996881045) (lf 7084261378811794538524) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416787) (lf 698139315229851656) (lf 16443416787) (lf 16443416787)) (node (lf 16577798329) (lf 1107999867945271376) (lf 16577798329) (lf 16577798329)))))))
set_option maxRecDepth 524288 in
private def p40031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81c20c82e329570784a54c8b5294f255c43e440d80fa14a20dec2cf037a1026206847d0811259e3178524893b1b4c3f2894912ea259a0fec4a3093a127c66d41f983fa00740fc54a5a08641dc1f89064a94705f40df47798046036c9cb47758ef21b5c3ba497f92fe22fe4ac88bea943095c0be9396a93f31ac4128c68a93b1c8c3a6549b86520e12a4cc71b05ad180e301867aa92f02d4078549589aa135c179549389a610d2a48c6ef0059523e0be81f6a91b22bc08182e0a917134427654898e264ef2161c2b100760d2c161548782fa0712a42c0b50231520e05a80f4a9034bac976879725d14e9e11e93a70cf551fe15c947d8e860bcaa3dc3c328f311c42785477905e2f6a4c7c98f11cf11e447688e684b708ec12d547588e213a2a39c4cf0f1951c6a3882a1051e0a6c5c35471a8e22e341418b9ea8e30a2414a8bfea8df02d4079546d848208ec079546b92ea257aa34c0b502350cc615d83310059519e20d82e2a8cb133c274546386de1e3aa30c01f0de1517e27b806f0a455176454896192ae2582a2dc13720795166240849306c5515e02a81c0a8ab0ae439f86f0a8a70b8ca28c7931099513e0c286290bd5513604988a5914a512e4ba884e919f25a446754498f262532a23c01d0046046a4bec97d124325c4490544589fa510e0258518a8831bc440b87c70cf550fe27a850aa87b25cc47d4007800e034aa1dc2b10585300661e8c0105162e3aa1cc13b0292051c8745161841e082410a9160a86f2bdc1428b00a86b0e5c3c74b07960e2bfc0ec8af6a8670b9c3c754319e4e3b1c10782031c4a01cc77b4ea79d4e380c1018dfe9d4f083c1048ea6a857205ca15542f89ea1be429d850aa85b218c453542b8f8a19eaa14c3eb0df600fc1625427889e5096457897311ad508e0be81c0a84309ec07dc4d70f2103de07b801301f5507e2e8829102a1507611a84c3039a09b2a0dc235098e041c137427b847a09eaa0bc6232447211444a4db3904a32fa441cbf7104a2fe2279c1c91b6620946d841c9905a20c46ed41c3838600540e444f189e611ec278483f80aa145241dc00f107620e2296c75b0aa9048605b857701e902260408088811725c4441408989fe18ec3a0852c801b1c34289400b80be0184031805d024a022c044813b027a00340909119238a48ac9118389107e1c7400554058df60b0a005c30124a6002c00082f505fa485ca0b9238907f016c18092530572002c00082fd05e648e417a8433242e496437d8721107d048609e813b024a017c030805d00b613fca028ed7221646f48df83890e8a048429693d10d6a135413d541989fe4fb2a0bc6fb107f1d344a78951107620fc45288db0586114419c84d907955056317852a906f235c46d8837107e25944a894138fd61b243a6541189fe1cdc295540f87a210daa06c0550389502e9f988d8a8130fbc953540786720f2a9ffc17d03f548864ab88da801b04f409d805f00c2017402d840f001a501488591bd237e0e249e8400d881e04f409d813f01160184031805d00b6002c0009251223248ac911838905720bcc36a86df0e3a1cfc39c82f524ae494c90b86fb001a1d34910894f10762294161833906964ffc92a540580b6500e27f93f0a80313f415b805700594ffe2bf87728b0b1c4c2c28512a7fb15fc2ee53f7a7ee1d329fdc97510ed4fe674f8e9d0cf54fde9f9894ea7eb1c6c02b851691ef24fc47b53f392ea22929f8c6310a4d4fbe39b93e6a7db18c429548ad80a610040e2400d8e3e1be40058001001a1d3406589550586210e42188ac817b090405e53eb8176046a9f4c4ff0a4d4f9e27f8528a7cb1d141cc53dd89fe4f72448c2cb005906e60dc8890a7c716bc9f0c847112d4f7e3ab878aa7bb1d142945221a48a4f4491053db85720bca9ecc17d03e906e64c38940835b06e40d6802c836b06a40da802c83671a640d953d789fe14b29eac4ff27a71d1429653c784764f1a9e8c2b90e8a0bca9e7c4b509dd4f36479886392d2218a006c71f00194f1611d93c49227261c489487992ae21e29e5c6950b194f264ba88f0924f261c493491990e6250a423c847123122f64bd88bc925f25144974845908a24aa46ac92f128a23529e3c69b278b12d412d53c391ee24fc45553878d364e1a006c00d00021be4285874d278323c44ba894ea77f08f4120811aa77b1d5c3b853bb865e0e629dcc6e10dce1e2a9dbc6d50dae1e2a4c0c88d13014ed6075825aa7670aec15e8498a7630cbc1b453af915e25cc47753ad8aa619ea9d5c0790235221e423887102a121ce4bd88869093212443953a9859212dc1b1427d822e09f29d3c18504f526c628085030cf526be4d889af00594e962f185faa747178c31153a18eca0d429cfc2330d2209329cec4b903624e029cdc10716554e669cc829705422c629cccb0305362e3a9cbc25b04ae12e40e253958e2e1462465c8a30f2725cc45747918f221b7c3c9411f823e006c090484b9096232a4a3c837128e1b4a463c959118d230e4c388c2a72705f40165391847a09f24bcc97b12f123ae475938f930e22429c6c98d1133251444c4985930e26129c5c47d086d4e2623284b109d14e1e11d80ef0976096a446c84911194e1611980c7049e4e0e0a88259910e25ec43741b3847606cc12c5381847609629bfc5510b154df63ae84930cf5) (ReplayFast.packedGroup 6 0x4a3c40487fd10061c34a94851925164aa495391870812193c320821307de21dc5e192770c3a01fc8eb487784260fbca0442ada5422024156482789be1142156d28b252a4a843fe880310ee41f4156831924fd0ab69508803254e1ff495482ad11b249da156c4e10f7e1cb4037841b282a22c445c88af12ea23a44b9895f12de227446b87e70fd6113422886150c3a0f741f7820123ae461c0be80472aaa542ca4794a3038a049412f82430bda48643e988270559236618392a090ef4a9c954928b0dfa4a84031853329f24a3c3869529230e084c1f7887724fe502446c9276a813106ca13941491b30c0495048778426138422988d911b625d44ab8877116a214ca0a808f24ee04c409e82b922565024873486992e621a2a55c063040a05e4a55555d8046048aa55c4250c3a52aca7f55298e1a25b2a04c4fd00a202d428c802d0bda18240bb94090341258e45c87d511d2258aa91c06f2a4525b630594ee91bf261c46f84788dfb4a8437e896d1012020c93b82b300fa44ac03b907d0102475c02d928b041a1064aae82dd115e25cc4269529012d55760408077010649dc83e928b00b601f489591d72aba1caca5c92a4aabb54a4a294d5d974235745db550b8de61c0ca83d467288a4a3a4b6d2a10dfa20244b654f3856653ca6aec4d704ed25b694a896d00e601d46ae92772516475c20c87fd2a0d35760398d5d23ad25b694a907d2a164a2c27b805b23ae1ff440192a9254e1cb430e841d29861efc4b6555b8e120262aacd46729f5542e03f807924ee44ac90c812f2a15555e20c94feaaab08a402380a88dfb4a849f786fcaaa750543df95518fd6547c45c55078876533c5e646fd8dfa41f49508809252a541c945554f89e22f4aa83c7fd10064aa4953872d0f7e1d3c183831924ee49fc037841b282a22e4474896f0fce541c3d992a2aa9b461c94592a708120fbc5e04d5da5161ff4401864904524aa49538409230e18741f78d5caa9713f428c5549a30e551e1089218aa4753fca0a840f2a464aa2aa2c69904ad550e36b878eaa832c645b084b504a954fe945927f2432137c5e984e9271212d45c794a3048a461aa9ec47f072d54ee5b08b5b2a73133421a847d09d123464b9887a8dfb4a8446886fcaa6f106417155258b12146aa80c4fd2a4925b647f896d0fd5519e305860d2a024a3a1f9c3f707e61262468c8d12a115056159946691a323449f7929491a3018c3fe92a911a249dc20d94ff115e25cc4269414aa6b05e40f0553382764862a98c737283154be37186e5005954b61b7811caa5713dc21294c329fe5386a7088fe91a30c044685529825e4862a93c4ff0e12549602885890a2d161e2c385790cf518d631a867aaa4718cc0fd5415a9f253d404a473589fe1cd4a0a48d1a4fe051c90c46fda542234436686c70ffa4aa437e92772a12018420d82e3115e25cc42694f9012554862708450aa031c0c95346fd8e721bf4951830124fe1e9ca8046fd8dfa200c953551f91d225baa8ec97512921b4a4b6c93f12d9546e4b98964aa33461ca8bc20f2431545605a81590239234695093ef11a1544e22884e324315446159806128cf1cbca3340998eae1dca04bc09700020262a87c4f5006e1432468d2a1252a2344a859276aa1b1d5c3c7550b80c653e43fe880901264aa49458855083624fc45b94fea897087c9ff48d1a8964a84468950990124a2a468c73905724a54031870929f21ff4401809325524a9c42b88550e5a1efc474893f12de2344a8387e7081e0bcc180836f24fe13841da83390f4e4ef49525507904254069ef92a4a9df13f4a80544ba5424fbca7747ed90e6224a3f4d44b11e11b3e3f686cf0fd15416159872f084a0b8aa77d2a3254253bc94a5503a54a16ac895550180aa1462a7fc2b30e620b8aa7dc5ed0c16143494754efa9f653bc93b54fd89be4862a7dc06329f2024c3fe94faa9f300bc01b803329f153ee9548731056613dc427885710aa25d4474893f1292240445b852305c60b843f0836f0da61d4c3aa92a50e661e3aa7cd187251e182ca7bc4fd0e1a1462a29c2b3041a1064a298096a9eb085490c54f386ea0b82a78c36f024553be18087b324fd5236159948ca9db254c3a654eb88320fbca1394b0a9d30044010871729cf182428c54e58c160702a71d3c911f952a6159820b0832076ca5482e2a9c324fc45b54df8f564a8aa6ec66b0b15536e1ad80f50aae162494780370a155366008801b0dea5362a6bc35b29ad536695186f906b64a3ca6bc58901e9535637a874c8f2b1cec3fa86e70f2918b631686290cf5525e0be860b08d607121c6d43d12990d6690c81250066461c0be8037251e13f4a62802f1e9e3d2c0a3812f24fe44ac05a802d057a0aec1ac849904e60e34a42435986b2094ca4b54d386ee0b82a21c4ff2885534604193dc8f871f0c38b86f0a99f082c90c54cd8e2e1824a22539589fa4e52a65c05f03c2000c04a54c984124862a63c4252961531601a803121cd530e396861d0a455306a4e806312a652fe04a94bd927e215221ec74100ee14aa21dc43b090a10f2a5dc04502ae520a0eec06504c20772a14c2b1285152c615994b0a9730dbc3c8486b85660dd41708109116625a443554b7802a00440fa54b5802207daa59c2b305c2514404a54b18e4a01ac17154af89fe1492a56c2b302f2)) (q (ReplayFast.packedGroup 6 0x17cc2f886a70a96105e32f892b0c45104ea0a83e9a8921d3215ad1870a4a21f48eb822312aa4a3c94582b525290cb6009811c856b010415686f90a4a1c8c27b8f4d1e920bfc93f885525521d344a7894d12a225d44b98957129223c441c88fb11b6142c28685230d0e152c2f886190cbe24ec4a288e529fa11442298413082e1f841f4819308f20ad4007832d0da5255629294cd2a9921f643e9294923f0ae4a4a827690fb14948c3928b10fa49dc17f88ddaa1249fa45cc4df2a9d21f6156952b29d6559c954485580820ab437c872309ee1d344a7897511e214342fa95668ef348648c38f4b21ce09140a095408a571a6c3bc4525a0fa0ab4001853f0a724a3c94a84fd0a4a016c030805f24ee475c3a293ec8a4b41f415680030a7e4a3c27e8539252a542493f852b10aa182c02a85190daa1c5c95385250c2a18bc31892a923ae1c844aa87bf0fd625ac4ab88b52962536a42ad07d055a000c29f928f0a724a5442a863109fa557a42ad07d230e00cc29582ad000614e494a950924fe475c0bc820510aa185431792a912aa078443e8957116a52c4a68927690ab0ab483e80030a724a5429f928f11724aa446e807d010644ac93b8855298d2376156907d000614e494a853f251e13f429348b989fa21fe3a0896690ab22bc4b9884d011e537c09387132a02439a295d07d055a000c29f928f09fa14ac30580550a321b3e38994de8a57000c83e82ad0a7e4a3c29c929509fa14ac318955e8a574a2c83e91870426000c1568539252a475c0bc852b0c2a18bc954841d03c2220443f88e9127e25bc46e86cf105a1142295c003055a41f429c92952516461c109853f251e475caa984fd0e9214ac3a283228d9325ec48f460fa85619ec0c285ea8c07020c9ea442d8c1e180a001d50924fe41f41568003085a185431786312552475c42a928b12aa1b244748857110222e24aac42529b522e6a6494ca90ab107410686c911d25592364c721282510b6a84927f20fa4a8c216806129b510b6951800320fa0ab4a4b91d710aa10b4954872129f20204156944b081e10ac93b82b311720b8a216c8550006525c8eb8081254641f421686c928f92156001949723ae0204951822509fe0ab442b8855291a23a449f927712aa22dc159872505c6103c0fd80150e9a1bcc37b86f9254e539c94754c589ea143245cc8b911d225543a686f72ad1525e83e9497299251f2a4bd2a3055a215449f88b7291a49dca63880125515236a8192a3800613fc83e956325164a8c83e94f528fb000c27f907d055a025401b8033298a4a3c8c3860b107e1624a6f52a3800613fc83e9563000613fc42a893f116e4a8c040808925525054ab053d385660b8a951c855127e22dc00184ff055a475c1ac927701064f4a1acc2b30e4a54da001d07d055a4a5427b872300c6000c30a852311fe23ec49f897312a62134a4e86f70df24a9c94786092a4a4a8a001d295000641f403182ad29b2475ca8c92772ad60d6420794ff100e22e495388e912aa542a951d0e7298a54cc0494359800608941ac907d00c60ab4391947d22564a8cab6894d12e65234049802f006e00cc9479497230d55b6156950b293a4a9c37c928f0c1254960289524aad74a5400182ad10ae23a44aa950b2ad3201c9535519a52a000ca81d50905fa49faa6cd4d925524a54001907d00c6542493f952b29b70bf493b54d9a52a2004001547d80f21b26a25951886b30acc83e8063055a1c8c27b950924fe025c04a802f006e00cca62928f230e182ca92894f129a25d44b988f1115e5234a6c82e122560dbca8a4003855a1d24191928b20fa542493f800300fe1b24474885729ea0d62951d0e7298a4a86093809286b3018c1ac46c980fe0ae4156872312aa25bca6d887b25525274a6a86c925464a84179873f0f3e4a92950c40f05da1f9ca86877f254921ee03f82b9086651f2001c2ad0e920c8c945907d00c613dc8eb820d2ad2025c04a802f000600dc01994c5251e461c950887b2552530c1c6952490f741f410682b900c613dca84927f0e8621eca92894f12ea23c4a6c82f329b70e241c59502a9b30494a84927f20fa0ab400d94d929b6537a43dc125081e0b94a92894d12e621ec0ed825f0202047c895552589fa0ab4391949d29aa1bcca9292a2aad341f48eb82ad00c613dc42b88e912022554a6192a9293a1bdcab3c7f9254d504e4aa896f2825559642b888129950d6604b83590129534e15994d2aac7016c0309561a7a649daaafc0810a4d554e156808329d249dca7592a6aa63197c495c92b12e224daa8bc72529e5544e09e8092aa171bdca4e55098f720ab2a7cd1870066545c04a5467a7825272950c2ad0a7213dc2f6860b28ce4a3c01b850d0fd20252156c2ad10124a8231cd451011d18d631c8634a95b22e436988e91295509604095308c03180433d495f80d652b246cd42508a1235e39b852989fe14a2156c2ad25421cdc27f88d70a5301dc29448d791b249dc94582ad20fa257c04091d708320834a7c92a900c25054457897311ae544aa7cc7fd2541509e030872f2aa5257e15693ef2541236695082ad113b1cdc37ec4ff010614a2156d2a12a120ab437e907d00ea49dc03991d708324a54398805b25421ff440192a9254e18743df87eb12d6255c45a95568dfb0ab402d801100424a5437e92a10a66) (q (ReplayFast.packedGroup 6 0x52824adc23b272d2566255938488271c94209491f847a247a4abc0612811254640c937c929712b49d042ad89fa0ab24a4c05d2a2d251620d942690ef018443b493f80c253ca3e1c4fd0f8524f6037952a927313dca61493780de555a487c2b128090936119824c84d308d4134426f846a09ba476c69b2769207e407881e858f0ac416342c185620b02162c2b10589093e119824e84a308cc128424b8466092a284c4f50a11143e27a850e84e308d4138426d846a09b2135c23504d50b7615982dc8a4713dc29142e185660b8216fc2b305bd09f626b827c90472044411417b91da05ea059c8ed0165226e476889a911f23b44474859928a2162474c945121d215e4748856908324fc42048ff927e23fa433c93f10cd20f64ac883c921b2564486490592b22412438c95910e124ce4b8893290eb25ec43a485b92f6216a484c97b121123864c388e091a7261c469493592ae25aa450c9571141227e4b4889e90c325d4430483592e620d23e0c95d0f8124ce4ad87c08da7252c369465f927a197a472c9370cbd238e49c865e91c324cc32f4875926a197a23cc8e508f12176471847890b7238423c417b90ea05ea059c85d0165216642d80b2907b2164059400f907a003a41ac835001d2106420800e92771b9c3b8492b84765512478c73d295d236e03794fe881b13fc206483f8572525241bc2b729310b0e38082c28f97140ca27452d8a0214b23bcc6ad28351d7627e883e8d9f0204a01458589fa1612006c4fd001917ae0409418831308fc0c44555902e1f2a292c5010aa9095611d825484af08ec12b425d8476097216bc2b705ad145627e85148a3713f428d452190321d7228bc5030bd509e611e827884ff08f413f4277847a09da289c4fd0a2d143627e8512885f020c9e842f389fa4fd2156c5810a2d07be2468487086d00160f982e5023d0006292893b252a001403792770606252415c8069225624ac03985210146055c286800103de05f49ec810b022600b437182f283df439c90c852512764a54002806f24ee0c0c94582ff129224ac7a5918704220914a9f8b8f08f60952000c52512764a54002806f24ee0c0c29080a30a1a0bfc93f928b00d244ac90c84df02ae439c000861512562524156872300e63d2c7a7840f086610bc0f781f305ca4aa4a9f8123106e084405d844d230e18b41ee86070389143649d9295000a149490c894900de49dc15c892b00e60ab4298928f0a1a13f43058515288a1c4c4aa45218a4a24ec94a800500de49dc181928b05fe49fc4a4892b00e60ab4054804b008e011494785312432137c3bc40018a4a24ec94a800500de49dc181928b05fe2524034912b125601cc90c89650146055c873800103f607e40be8273230e0844286953e800324ec94a800500d244ac292896502ae439c051806f24ee0bfc93f8303251624ac4a4921909be000427b82ad081e10bc36785212a7e5274108894f12a2461c4ba895702fa23c446d94fb1e99148649d92950a4200124b2c93b252a001403792770a4a24ac4a48069225601cc0548013002a047417281fa8a1b461c4a4893b2516084428649498a4a088c495493b89fe1494495807327e10db6085802c85c71c9415983e905c50d9e1b3847f06d924ae49d8525125601d48eb806d27ba4a5249dc525125601d49ee80048f0b197c23c87851275149e27f86150a4d24ae8eb92770a4a01ac0028077125622bc952492b8f3e0ab247dc02301e1237603b88af8e7a4f9a440c07727b910f627f862f087914663ab876e856b1c4ca80400591020ad494a82ad25160014298928f2a92149402584fd2516080430585190a2a1b74389896720f90016002928b056a4a544579548800b0ad415692950a4a49dc15c8075000a14c49478303251655242928201009602a427e860b0a321454389895520f91e164a288e4800b49dc4b7950325161494002892a8a170ce40674005a30e23742928075056a080415692950e4613dca4e894d12e623ec2918615000a142c9544005855a4a5439184f711ba52744a6897311f6148c30a895112ae236c4b2894f12ea23c44a482b50402530c8eb852500ea05f40fd840f11ba011c90c84df089a0f740e2860d2ab24a9c00287bf0da61f9c3a98785254a4a8e39f878a8a17142c83ed4cf23ad142e0be850a9e9b11347a4c3dd038925be4b7950324ed25be15a954725151b3e29282ad0dee1be495394cd251d142e21981fa856b0ad494a82ad0a1614c4947860b0a4a1b3ca224967808e01cc054895582fa508c01680e50d3621562a985908a17142c93b88af10aa4a2a457c8dd0a4a08a415687230e9a25344b988af06b2475c039817d2a4524ae17f927e91bb149415686f30df2541a30cc7bf0c3a109430c42b5856a2206292831511b921f60ae811a90ab149418a927f045a486423884e517a520e626c84528fc302ec08e42b5a516461c15692950a4a0ad4298928f299a4a9c286822323ae142ca7592768c3307843f5951f110114368c3928b0a4a0ab494a8531251e533495383ef0812012c27e87491e96142c93b94eb23ae0c7c03980a902c6439c90c82451716551412b869b0a29142e156852505fe1ee493f42b5a516461c15692950e4614947a68f4910fa475c1118955251e1be415a92770826527402084f7129e25344ba897311e223ec285850d0a46) (ReplayFast.packedGroup 6 0x4c8c0ae80c30f6e011c9b591bb285222ac47b943f24eb155c2ee521991960d6290bc31526460c649b8807102ba0bfc9639129809602a410094cd2aaa088c89451d78f6e4daa8eac8791151030e061913186324dc2061d13109ea448437c9105007a08a4116822323764c8c909817905fe4b1c21d82b300d60d6445893c9107650fc0619218a3a71c948c2c2ff258d44c60ae912d80e202a2892c60d0389098e20c8262a2434494890936aa253484c8dd94eb26f5449e0d884b90d364e02892c16900e202d4892879f26f144961c7811ca2471bec3a6512180e21eec97d87a126f23d261c795148b2b010ca6282c50bda3d222c7c58f0cc616520dec793221a236c01181bca21b1cc403791098f2654b417050e587261cfc9ed436d82fa0db4a4750cf89aa10e2303c94f279216fca1746018c0e18027a5c179040e076a73fc17d28190cde19b86f09cf71b7c3b74d7f89a213ba6aec7332a19092637f80ad007a0d1c06993cd287d091e12382490f0935469dc87f4991b01ac1ac4bd9899e13b25b7c46303f107560ea883a92d31be43a646cd8d2a162a26dc94d2939098e37c82e2837b103c0fd40af80021b3426d8001037a02bc8eb86cd12d201d49ea830305fe2dbc1314b9d8dee1d32131d27d04c64a224b5c03d2515098e90b82610416137c5d0826317a525a603a93d525391b368eb80af037a1b344b589690636448488691250832448c888820b09be2f34a9c8bd296df1674000497b8e0653124b9c20b242925ae0578001037a475c36689690b3a0c6c953927524fa4a241ba8f4523aa485c130820b1ab925a618c86cc91eb23d465381cd1afd23d60e881cf191923ce0e885228d9b1b3489687b700012196305954a8d9b4aa4000859d0f6e4a5a2f9c47b087d165e025870d0a25067e33586c4833b09845ce40af800202bc8eb8229045a06748849111224a067c0b1912309be2f648968803081244c41f784f11aa1067e0ce92a9037a475c000819f09b70c1c4b9912c833f08b48929111221a00048908419033e448c4b584df2a75067e0008201225208a4884822d224a067c18c912c833f01b41ac94eb116244c49e494cd224e01042de942e833b4aa48eb81bd033e029c1168001060e16748ea9217251249d409b826108322cac0ce8b5a833f08b411480010b3a067a1f0c4b52701067e8ea9297230a485c944806502f204dc130896924ea01d4053819e84c7134413b419f9656247c39f8f4a833b135413b40af840206f4000897b045208b45b7886525521b3473f8e7b219e449c88691092222449489480af225a200c898840907de17d43278d5a81ab1a6c12b40af80da09140bc8563007a4f4494586170c3623cc47a8863113e21e406880d5033e06742cb80af094a17cc1f0865f11ce136c13182a88d9b000495486cd0b3a4392366c001037a25ec114820110ca2dbc95491d309ea4a7403280ad007a158c2ce9185274205e4068885f10c620d447986cd287d474e2ce928c91431b1ca1f486596de219494792a724ed219695491d30b3a4a348729217274200f42b180ad04c2034443288a10b820aaa8e9d1d50a5e474a9e8c03d0e464a2ca718522a53b16748ea52198832029c5ad497b8096475c4bd90cf045208b4a669109222244948988409048a0fbc613892b04ae1a6c28a497ba3ae012c00092a9045208b4a66859d0812439490b9289230a4a7490c897b07de095c34d8d58a76b1acc13c53a1a1ca485c1229184a72f05e401c80ad10754e163089394a55301dc9f452a780ee50427a3cf451e8e19ea45cc563287d06f603981bd1172011c0258015044607dc0fd84d5272219a433086b30ca6200c3095277a25214bc8934bd98f76448a5b7cbd9222204b486a41bd91720114025802f002a01cc00080a503f6103c93b81bd225a44a48679127251623bc3c988db224225ce3dd82ff224506f693b800100e622e40258045002a02940fd89730146011c2ce802f252e43949469185025a02b42b1928b160623cc43180d1032a065c5a98b6f08ae1f6c0de527780e64fa24b9d3e924ee4a5c29d928c917301cc00088b927d225cc18d92a692e701cc00088b925524fa44b9537d816e15e429652a980e64fa418a92a7a24a167494452a580ce545a94ac72505c14a4639e93d6a51f44b429d9126a4ff538446d48b9800222e493f528b8ac650ba93fc07327d244442ce9216a4ef14d42979290a433155c2b18565251a4a643898512a30f1d443fe88031abf15543784c4f82ee20ea4b9c973000125ee2208409230a43944bd929c92e725cc2ce91230f7644b24c3c0d7005922e622080730002261c8eb8f4f014e357c6279187243208442ce88b9224548662ce9108989f1104278859d0b8e313a6afd3e91abe00028ebc5c30001461e0be948f03f644be26a912b8d664e42873c73327bd357e3de927c930f01cc0008f4f077e261c3c88ba2989f194c5f18d9904220a5c2249109189e06ec6af507d8d2e12e412d4987a7d200043c889869e9f01cc11180a89e9b1a5c12b4f4b9746261a5ecc1370286433a5d1c59d0b3644ba4c3d1290b3e4a6a4bdc24507de309a4bac6f9293925ce93e87bb252d25c65ec8ba3050a2e424b7c283189d25ae09b814d22450416082883a8c1f26c430749698e4a52a2435c06710d5259e03094b292cb14e4a60495d8476)))) (q (q (ReplayFast.packedGroup 6 0x506e06190c90062475429b853326d64d1c0b0870d2a5246ec1f582132836023c427884d27e61e4c16282e127ea1c141b7921326f601e4304832d2a95536618092c701864324a59910500624754a0994d8a9cf155ca71c707287d53669bc872b01864324049884d0f265362a4ac72b0062049ca4a54e189c649b2a6fc705058922e638388b8a9b74dec4029322a9b31e0c17045218aa21482a67c3d108715326a12935ca9871cdc206540ba816113a8eac0c32192018418092c6834347540d054c18e560b82a59c317264652a49bc8301258e1cac06190c900c20c3495983172646530417093f506de0dfc90994b322b9530606190c9006a22dca5e8095011e485ca60935ca42f030c86492170a6601449a354c18186432439b840d24324572a59c0792a29501ea0382c0a953030c86494a1842a49b2a4cc14924d9525e3958061026652561bf948d812651f6a2882e0a89f083c936541b81864324a09c13b24d9502606190c9040a4fb6a129212a7a3058408e528f8a9a484a944c80926454866097926ca42f030c86485370a664a3a884c0c321921536104926c81874424022854d264608b4061935d00ee02a40b2815726d64a248ae40c38a9a4c8c0618723242d030e2a693230186485e18d937081874424022854d2646030c97d9217003601d403892c722ba4a9445893f30f764dac0b2830f2566486429893470b02145407a860b067246ec01f890ea433030c97d93ed242e01d4963807122ba0fa49525217a21201142a69323045a485c05451098a9a4c8c18192c701864bec884921300d60c6c9b88725061e4acc882803b0686243c451879329e6457403882e106de08b43dd936b02be0cb4054512590124dc2884d1050a9a4c8c06192fb061e0c6c18192b326e24b1c37d8725284e228c3c992a522ba44a40af91090d9e4d725d4c07102ae02d4886454d8a9a4b1c5d49371224a1cc490c5125a24a50249595125a7a22ea49b8854d258e4494385870d26f64d1c1f68043058a228c455879311ee4fd4a0d921326d650949ae852f0b7a50fa892d3d101864beca09936b283622c49f99427220a01140b282ad268e010ca0282c523760f741f682292aaa4dec00e9124a84f00ec1a1943aa8374f445d4937101864bec2a692c727ea484ca12935d00de53cc8ae815f2211504e06187bd25f54f46a0492b30e0a1c1c9e8540997520c4c9b8540580820fac162510980de01cc11180c325f602a4009802f009201149599105068650ec88488a2a7eb01ac20c93d2a7e318c495453ed8df21bdc9e8d347299a4dea5d4c0c311031ee497d454d860e4dc49f8901b203e0be495982b10df62ea41f683eb26f646eca668047045218349a381c5008605dc0be9213110213d4391853100da52744a7894d279220eca1e943f298a153429186870bc61a9c2fd928d924223925d4c30726e20be495986fb00ea2ea49f691ba97530be495980c325f60c1c9b893d127e201d4a1488a924424a3405491292566030c97d8165220a0d9c936834304222ea29e8c04b00924d1c9e892b2a7e34fd49f8940390064dc29f8d3f5299a4d1c1ee93d105f24aca946c0c325f608049468452a7a31be403a93d127e14fd61ee807508824dec17c92b308121c149f6d3ed27e34f749ae53ed80ea4acc06192fb060e4dc4aaa8229008e408480e93d1268e182ca2285150daa4fb429a936b02ca057c2ec85730afa44141b3926d22ba194c31683432426247c1058261172d4fb6a4e894f27e60b1401d921722094f46021853127a20b128e9d1d3129d485e0ab8165242e45729e8d3f3129e5272944c59f25111b2e0568343007601941588179048a033c42f8867106a22ac365943aa79b23e442182c4a7430faca14940b08a54a760ee926c910322049ae52978b024daa947d36b268e1c34156528d89be49b28c2c04906cd44c6383943b27865312894c7bb26d525565b88b03039e2caa007c863001d030e8c283152646030c4aa91bb06320c2c9b892b30e4a4486a1486fb27ed030e061915d00ce25548dd8315264644849a3804106164acc38383eb058a228c3c9831926e21c941ac853105c2484c9ae837f0bd61cf49bc5121a2420c2c959512192aa46ec890936b02d20c5499194cd26f60fbc061915d00ce00fc38282c511461e4c898912906b201cc9095289915e4de293bc5ab26b9486646b935ca24325548dd80c322ba0c6418a830b26e24c8c95985350a7650a401f935d268e229c03b912910c604940b1926d220a091405685cd01a12556061915d008e08a493b935d09fe01dcaaa816902c60c6417f831506164dac8829371258e4c8c95980670df600ec890853b268e4e14305937b288a14541f686dd12aa0b1490c9212a24349dc9ae8077062a4c8c18c93712aaa49b40b4936b0f424de494886312426082c89052778186457493b9288a51754a49a352898452011c17f92c72aaa0c54039831906164c8c21d921326e24acc49b86fb11624fcc94485350a624dac9a393850c164dec28a83ed0b020b1401d9104a51310645e6820b24d949de0b492178b3a4daa8e9d3f3058944860e582ff062a029c963843b264610645e640c382ba01c418c82ff062a4dc4963932323a6485c9a380c30a624d74aaa91bb27d21b3c30a895f2425030e90b934706164acc18c93712242441401d86fb062a) (q (ReplayFast.packedGroup 6 0x8ac0e14359aa5206961c892c7018643248ae805d237600cc94e932304260d64092808f020a484ca598391258e030c864929d264646ec019915d00ba084c1ac8125011e21343c994f325f606949b8830d25665384ab141a5818643248ae91bb253a4c8c1c892c706b201740198213024a023c426879327a653cc97d884f27e650a49599539268e475c38d805701864324019805d0426049404788532442213c9fd886102ce49b48828245015a033c06883390aae548c28d8443034954e606190c9253a4c8c8dd803322ba01741098359024a023ca5e89532acd52ce39884d98e4a4d74a129370820b21344688793109e0acc9fa841902f21b4416e81051e950d6606190c922ba4864a9c92fb237652cc1ac84d90186432494e932304260e44963803322ba01740478853297a48844a995632566548c9a3830d26e21c94ab3c53f12d1548e02b9523106d558e42992210186432410983eb08a506962f681a4aa470f7422954b386b254e41e192faa80f0fac1604359aa724bec8dd83590186432494e932300664574a9193712966213c426830d27e61e4c959956707d60dbca0355238de61be437d86f7268e4acca91937a86b346ec06190c9253a4c8c109803322ba01741ac9219011d0d661c892c72ac64dc48dd80c321924a7499182130066457402e884d0f260d64909956912ca4d72ab4d4ef23a9558ea9c92fb2376030c864929d264600cc8ae94b3109e21349f987932ac60dbcab354b38186432402e92192965559e1c892c7018643248ae805d2ace0b82a9cd1bb0186432494e932304260e44963803322ba017409883752a72023c9b8884d0f2653ccab3c2dd0e6210649f6556387960c3419c943b25654a7694e91baaabf500c8ae529d818643248ae921910124dc4a9c92fb07224b1c39280c3219200cc8ae805d253a024ca5e89530e9a1bec18492b2aa3f1c6ca8f529d81864324019805d23aa14e49ae873d0bd652bc909861502f20814047884d11a24a72a9cc391258e030c864803322ba01748ea8131254a22dca5e808f0126081429c921326ba53be39e85eaa807030c90c90c891031c141f8808f114a0b121c8c88126e24a24a01888126e2030c864915d2a724bec098805d29de4acc01a94b3109e21449f9889f29924dec1c89213041a557c1ee83eb23761834ab181c28723030c86494a1072116563838594872353bc959915d23aa1cfca9c92fb11024dc4aaf83eb237605f403f80c3219200d402e81312966214c91094032a42103c9ed93d903f60e44ab2c6b5272153be44082fb26e1500e440937122ba54e497d820128064d1c18293232aca1c34aaf83eb07da46ec9bd861129dd500e4409371018643248ae953925f604c402e940326f6559c1829322aacf030c86480372966213c9f994c92acb0bec9595563848649b413084df0551500e4409402aac3013427e8611005a146c06d81c6aabf030c864803502620174aacc08f2aaf214c91084e108a5506e42992212835209e41393228dfb475439f80c30dfa4322aa9c9290c3d553e0288514910354e4440554d8dee5526019954784262592aa2c6fb284d550638d80570a3554fe05b852c8dfb14e437e935caa7700dc04a5539a3aa0e2ca9955378cf6060428b55338f224752a96d4bd12a6030c864952b8a725272950c03100ba4a82a92c63127a9504ea098092aa471824a8fc0572a9515362a68094aa33153404755178c56189433d41a183420b12a84d4f9012d53b6a5e94ecaa0f53e497d5499a9324daaa27c0c3289e4322a81c2050129540637c94f4a6f3182c3ae51d5a6f247543cf9370a4ef0c24a549322a3ab030c86491d525f649dca7cc14724d9536e38694faa4ef475497d93790186432493b935d00c653e490b8533220a4d1c0189529237653fc427884d27e61e4c94792c705f64acc1a1942705821c141f594daa9ff54a48dd80c321924414018944f011d53e69bc927726ba1ca406190c900c6475497d94f9268e1c34a7f92c706ee166c170936b116e52f4a7d809300624412a7fd4f9268e4de493b935d0186432403191d505f653fc2cd936aa9ff1c34a7d910525f6030c86492b3006a024c42793f30686509c1608705060a4dec99183eb237653f602a9384a9f7014415654f9a6f249dc9ae87290186432403191d525f6406c80f8037012616842d3859b109e21349e493f30f2650f49478523258e0bec9598707284e53d6a62943f0d0e178ca69c56f121a238aa0dc82724d9502630a93d6a51f1caca695277a986475497d9379018643248ae92770f26536496385ab113a4d7293bd41b264653d406190c923aa4bec098805d26f2213442f8093011e53e488280ad251e46eca049276a51f53e488280c3219253ec9a38533251e4d72a7dd4f50e1a015418885132566155c1a180d2a9f3485c9ae80c321924a3ea12928ea9eb030c864803506224acaa0dc0c32192506ca6fc03700664d1ca9491baa9b31cac49f54c987da537aa59c0c32192024c047820d0426484c8dd94252a524d742999346a837030c86491d525f604c402e93790b56506c9ae921327de0834041808f258e21343958793127d506e2d594c8a3ab4de406190c923aa52cc8828031061a0c5c18092b326464b1c39594d928364574093837f05c222dca5e808f0b5608349f6d3ed26b9506ea0d94c326b9) (ReplayFast.packedGroup 6 0x30c86487230a7207540178037006600c49a391bb220a069c0bf822b0351069e9b887230186432429c81d5005e00dc9a38033237600c488281db0a460d24959894d12a61e4ca5e9125034d06a61a492b30e36030c86493710a721c8c0bf860b07f206a20edc34925661c6c06190c926e214e4391890111fe215c4a9817f06120fe497d81db0c1606a60d4954083b7030c86482012a1105fe1a492b30e364dc407d91d50186408480e8b9d26f6100430882d72a820d540d4832500f605fa0d4c2d701de070a0d3c3592932025a0bfc0b50e3613f415b802d02fe069c0d482d72a820d741a980e709320e5408e41d5818643249b885390e4613dc1a492b301f64754884884f109a2144a5e8793287a234446789530a46449422581cb048e4a54963807b07260bd417b847925f64c8c2078b9d26f61c640ea822f24da014c200814709be0b5c19c83b483ab03ec0ea825f1e96076c8dd8177065507564e88123173202ac0ea447980f64392195c60d1159091e1a492b3018643249b8853922122134a1e87230f26148c8928853244203ec8ea926d048e4b1c03d90e505ea0bdc207882725f5091e9b887230186432429c834925664424426943d0a46112c30b8793224a1a9c428889f09ee03ec07e91d50ef6406c80f82b311b624dc260841f03b2075c99188350612153c19592fb028e02cc123915c8167153c05988591236197c23c85b30d761374157444ba6e2030c864853906924acc884884d24261e4c22592c70a164a5293bc0792aba07fa8aec0c32192051c1d482a88a170dbca99444b81f601e41a492b3018643249b88539221221343c98723287a148c89294bd12a6214c9108851113e213c43091d521ca0e4c17a82f725f64c8c8ae91bb0896008c0f5812288970d2495980c321924dc429c8723173a4dec38c840f01f601e415b926d09be112c1ee81470a16441402780b5024600b40f389e28a17137c12282a904be048c00980ab0a160b5a8aec3492566030c86493710a721c8ca5e8953173a4dec38c82f501f601e415b8053080205f4a9682d70df24d1c27e95610c220cc41b484bb038d449630a83492566030c86493852942484c89282f722b944961a492b3018649dc963832511b6103ca259124a943030c864820d03a24c8c46d82f7258d4e1607d807b00f24b1c90981d111b5442606190c90126025493b950686934dc407d80fd23aa1dec06190c92036407c15f803528264d740318539069201ec9638321074644a48848094a2531bec01a884f109a4fcc3c9890f058a4a5425283292709442607d80792212484a1a4c0c321924dc4a09935d0a721c8c031803501f644a488294b329424b1c1a488a311561e4ca1e94bd11b6148c00580930c2a08040e88125037a484aa50c0c32192018c29c94b325f600d417e93232a32528400555198df654b2a59c035027a5134aa2512981860afc9b880fb23aa02d47a492fb06420e4c08e815b2251513e07d807d23aa1cf49eb80c3219208343189212a82747548eb80fa80170254005809686934dc406190c9006a243c19e83490df60b148ea80fb01fa1dec80d901f00c24e1445b94bd28254e163928061252a4f4c1e784c125130e14463885ca3af01f4457497b8bea25ea8aed4a126454496a2791ba91c700dc4b244d9a792018415980370df220eca62943f0a9e1a1c2d98391908e238a1acc0c3219252f404a803700624d1c88281a58e3653ea0cec7250e9903ee8eb80c32192457402e8359268e00dcaaf8093297a254c0ce80fb12d24dc207dc80901f5067607d8391258e1c9489240fba3ae030c864915d00ba0d649a380372abe024c426879307224b1c07d840f08764f4c46d84d881f703ec0ce9289270a4e449c281a502fa475c06190c922ba01741ac9347006e557c049884d0f260e4496391d50d6a07ec040935d0e62500ea5c82e0a5130694110819da646475c06190c922ba01741ac9347006e557c049884d11a21e4c1c892c7242624dc20c945326ba1c74a01932307224b1c90984190186432410680fb22ba49b413b819c81f74c8c8eb80c32192457402e8359268e00dcaaf8093109a1e4c1c892c723aa03ec909841929720b7207dd4b32512475407d9384a96747542698790a5134c8c8eb80c32192457402e8359268e00dcaaf8093109a23443c98391258e4a2490989370832514c9ae871d280749b4100826103c64fee30a94aea70b06940be91d7018643248ae805d06b24d1c01b955f01262134a1e8391258e07d40fc80810c2a4d743988522a51308840d25219896a13b28ebd15d0186432490c91d5018643241ac93470a7e4dc4399853326ba52bc30a942524260e44963915d00ba475c42688d124da082413081e308324a2294bc0ad05ba04240e9883aa3af0d649a380c3219214cc9ae853f26e25094909803722ba0174a8c4359834a0e4496380c32192457402e901b203e0d6488295290c164dc48eb92b3006a0deca0180930a824a5c3ae437b8df600d4392805d109e21349f98793121e0b144a4929527a60f3c252837b06fa4a7646f88bb06a1475e0d2844380aa1c6c432435986b24dc40d28055270a4dec37b8391258e1c9406190c922ba049c056805d23aa182caa585150daa1b5c38d85572566110c458946305c1110e06190c9006221849f980d129920b14121932307ba))) (q (ReplayFast.packedGroup 6 0x43ac122918aa83f06c412a5125a24a371e6e4882f1b8d4e36328884a907b041c1c2883d0b6533be255892f0fa2223c4c1938499bf1f1c28b4bab885601fc9ec4b71896213b24c4c1d910464e34138484ba89e12d49b5895521ca2eac144828d109621645b98b5b08e210b432284c309e202fc5b883a3077a1aac5a28b7706521e043f18823131222f44a58b7497c7506c1c2484b896a439466f8cf11676130c0e6842d0c8a3d2c0728cef198e33b435581070f06152c2de884a979b11a42764baba89e4dac4aa8be3096a43945e684c3175619145f086ab03b211c427883a307920ef45818bb717ce03fc1948781283e0e12a27d36b28f20f24a2754998f060e12a27d44f05120a0458c544f971e0a0c581541f84e2506e44c88c8a82712d4872540b89620d4a9b5d36b19554fb607293c6a7c70ef427753c58f020e0a9c9c329074e0d429c2c7690d1a207a9bec18b0bf14dee2a5856ea6e31ac4362495592aa32ac4aa936b904a32b29aec3c709dd4d1e1e184f0995332a44178caa81b3037c06c802ca68b0f4420353238cd6164297dc58d23771c4caa5495592aa0a4c8dd9105906237124aad10512aa2f4c32892c79b3220bc6cd456b8ec615aa936c6972701153e25d854ea42f223c492454f8d2e153a882d21724da4412600c6ad180149b61e3915ca42f441490b865124d94ace259928b88e613b2936cdc705222dda90bd1bb224925be4b78291050e2c624b7c96f16e544964159124a42706c420351d9859210127a4c4b307723d228eac54b0b65153636c854ca3771944882515d88e613c2882c955192f325c5f34be397c620bc5f24c97904a2f92595c07102452556100828b05020a3488289551656325c89291bb0a9e45728ddc69722bb20946285125904a3712600c10704e12cae6008b2b0d2e366264bcdc718a6038c216495585120a0458c828d16e608048828697270e0a2c5b089550bba1b124aac6b112aa325c89281f916e22ddc5ad87e316da17743bf85bd241248146a8c73b1aa14496266910988be13a264bcb7716da0ee43c885dd0efe047c5a285bd27364542595d1051802153c5958bd3192e0a245b04b2b96560a3c1458b0296572e841508b2aa20b12cc25d8c019802441414b8285174144165e98281192d263e40887e3079e263a872c4cd08be13b263fc4c9099631fa456c4d7115943263a094aea1031ab40ec851f27c609c2425c84b0b6540860ca824ca03f19642b741bb83764e0280dc46909e1263e4c788229e970f047a4c4cf09dd274634b83e0925f129434380cd1237066c12848ad822644aa42ec3c909e1209e2b7882704a121661e4947890974f84138483d9096246a413c90d11151bf6497898c8d77149433d454f81c6096a2a6c6e70edd142e22f84f089bb0b941cb442d8d2e4f12211c69704b50e5604093e886a7133422e84ec8683032c07f83a504de507c19ec871112d0cee19d833d00de01b4829433d8676420403590588677017c030806323b10aa6383942684eb0874a47424795f6041c57b421fa9920fb4a05417f8e161c349a240fb80ba04c404740c3842650144528096800b475407d800523ae4d740618731258e0c0418292fb043e09d2061c50b09ba0aa41ca91d501f6475c9ae817f000a03f406190c92036407c123921303aa4bec0d38275060a4b1c2a682af856213dc427884d27e61e4ca1e943b11b6148c1a0833b0846107c0eb885d1076153c41e427581f6030c154921303aa0afc8ea81a9063907568ea80fb23ae4d740028301062e07549639323109a1e4c49b42478a160aa41ca91d501f6475c9ae817f000a03f43bd901b203e01e4216884f109a4fcc3c9943b058a087c25292fb06020c5c7a492c72646441446d82e107be0cf420a9288843f475407d91d726ba10b44268793048e213c9f993c9055e46ec0be80790a16137415482bf072a05fc00280c32192408480e83a3034e441405a804d024609d41a993470b2a087c0f3847906390d4e026870d26fa0d4a285c2af23760aa43838705268e53f49bd442d89ba075421692fa83ab13741ca8005062e075499144dd855e46ec8ea80fb23ae4d7400280c3219214cc945442d872a05fc06190c929f2024a157c2a9072a001406190c91012200c991937b07d6084ca6488a92442538422942a9a3aa03ec8eb935d02fe001406190c925660c44186932325f610b48dd82130552485c2999105268e04f4a7f8853100648849bd84e107de114a154c00525660c4499180c3219210b48dd821323aa03ec8eb935d05f64b1c398830d25f60e540bf910912ce2134428836f0f2650f444f88db126e148c20792130c2a49dc03c825f24da051c26f82a9055e091488280b5221a056c2e3936a885b475407d91d726ba001417d92c70e620c44991839502fe030c864842d268e14cc884884d0f2650f446d89370a46103c909861500f2112e0be822103f510b6a948004872b001406194df21910d6603c939286a710b4aa543498296025a123c17f01f647541b78393258e076e39882e083ab05fc06190c9295202520d4c3930f21069ea13813d289905fe00280c32192017c03193ec800b03ec8ea80c321924dc41a492b302fe016c02f806100c6484c963935d05ee1cfc1c982f50dfa10bc99192fb081e4f5ca278005024a506c04b417f82fe504c9ae417fa6e2) (q (ReplayFast.packedGroup 6 0x33c050885f10ce2e2441a88ab031e0b1aabcc8af0f66404c9f79578ab5b08f4ad5c84b1e55569e3d98a4b2a4a3f240178e672b4e3d4c02995ab0f72400aad5cfc92b5614cc9f78fe0ab573f2476595ab109e4f244bd8803202d56ae09e95a901263bec03194251fc1569e09e82a9115652f4ad3900327de3f8403185330125569e15488ab297a04f429f92a101261e8c74d8061202656441c98f6eaa4b399c0178057009601549b58f531c523b2c09e95a72b523becad59003121e228c3c995ad0016023c29c80611fc254947b755ad847e08f41008213296e07dc7d8840f0c6210ac7f088db1edd56ae01795a91df650947f08063011e083c79555a980be081404755a79cce213c9f9943b2a8a501c38290031f62201480b55a5815a04ac06955a39e3e14c479355a18476304c12280a3167a0514791559f8e62560aacec5690a7e50faacdc54123ae3f72accc8ab297a002aacbd43f2b2b1fa4049558d848208f41c98122849315a412448cda7e62332ac5c42b296d561672c85331cba1d142064edb847e08f41008213040a3d0476d842b03e955fe7a185331e8955ee02f82052a6955de120823d2afd295609193f8949708fc1208a4b14aa0adca00958b005a55dcabd83472b3155ee33386790b26124c11d84891cce404cabd83991ede0ddc53580cd140955ee17d95798f46400aabbc48109260da452a8241047e0adc01686db05ae08ec244823d144e2804abb8f2b27120a1452755778902124c1b486670cf2090411f8a552802164c15b802d2b160afc52584892aee0e64abd4a55949612042498369047e1224120958d2b0a4dac52a959507320ae401695792b2e56663ce8e6aab2f15a4acb5579a6d6399cabc8f52ab2b4dac11f82412aea5654abd90131ea60ddc7b782b92af200b2abdd575048208f4091823f0482564c15c802d09fa55eaacbc4fd0f3a3f32acad575048208f47358379024638e29b5d59526d6399aac2d58d1496120424983690cf208fc24486670482164c27e802d05720e64ac895932aea5654ac28e66ab2b0d0c1a38f52ab27564c1bc83751ee5564e33c866f0cce19d4740837727f15646120823d02455636525848109260da433c823f0912199c120823d1f2239447ca8f3d2b1a0d2c2c984fd005a0ae41cc8f592aea0dfcac7c1231d09292e240849306d219e411f8667048208f45258f911ca2562c79e834b2b1a164c27e802d05721b945128f5927ce0b0c7c288a30e6201bc3c982e106de048c0838e84ab1b3cf41a5823f048229542b48f8109fa00b436e8512ab1739447c88679047e199c12082b7280200b42c98f8109fe15a47c28ab12b1314c42998f8d06263842ac3cf5f06ea3a32ac2ce4d1c7239241ba83452ae9560e120823d02464efc1b7812529195606a28809294ab08fc1208a5514ae00b2abed3bf047e08ec120823d29e256040168a57144e280452980a70b7255f44e75581847608f451289ff14aa294405385b9139a55f61408f22aaf708f452b8a27020e3a342b48e3894971ecc52554f182be4efa525c23f0482292c01686e50dd61e2a525c48109260da4abd8f6f1cce1dec120823d09fa13fc7e48fe1007a1cc40378a4b1ea60d0c383943b29e2228a525cf6f09fe3f84037873109fa3f2401e86db048208f416b8a4b20060c4c714813d0a66024c42694f18f2653cc17094f11d35292e7b784ff1fc201bc39884fd1f9200f46f78493046208ec24485310df255f4ac088f711fe5314a1f896b0a461a1c2ae85e30d4e21d448a85b301fa0dd41cb8a05019a292aac0c06f0e62090411e88b7254a0b843dd8e9b06de3fd4abfc15f023155f627e8fc909fe3f8429887491ede01bc01e8e29064a04f41fc83fb01263b2c80b884f279225eaabdc23f04820ae401684fd09fe1ecc7338fc91fc200f4abd8f5305f20bec7149003027a14fc03187230df253b4049557b868655e6abd900309fa3f24383803d09fe3f841838e290a6655e2abdc4ff1fc213f47e4853114a555e603181a6aaef13f4abb834714ae15a47a182fb0f5e3f12abbce4905f61ebc7315575847e09045258a4900594dae1a28e4884d7073c1354421865220441a8929d11762614461882308420e0a153c2a726d555ce066824eaae320643ad867aaadf1a14810556d85da0c82ab5c401073d55a627e85010b15558e26a86b503e609eaab0c685053a550213bc4d503ce09daaafc5af108e24b2aaec6b503d209eaaa0c4ab018e093aa9ccb17050e2ca29b5c29d05222ffa998d331216614cc9a451058a5e14f4849484ba6d6212c145910510622f92a99c6c50cd6192c2c8858d00aa46ea4bec6890fa2207c4be93a49097212ca8c510590964dac32892c705264412a96c6e70fb90e7e38c82d687370e7c243839aa83f12e4a0f55238bc62382a8ccd9d104a366aa84c2e50875541e4188dc8a9ff1a1ca6954f985ca07bc1cc54e18e1e0b5a9c6c697273933c64c5877f104525be3c4838484af039412b4955877e056c1ce484b90964dac4aa8859271a25bc67882911b8933c65ba896f92de20bc5b9496f88e625bc25a829119e25384a7c8bd91a6153e61d884ad0eca5266263832901fe4e4c45d88c32931538605f80cb278e36daa6fc4cf251712d494549898d5e132c3f18988a95312c423384eca94302249ea8436a89f482c1309154a317) (ReplayFast.packedGroup 6 0x3f14018958f1ea20aa438388ab297a565c0d392a100c23a5cac68f6aab2f14cc4578fdcab1f1d5caeb94aaaad7014cab554ab847a3eb20c6c0690eae409c02c849309020ce41b195d72b1e57740c68e629f5b212c793418d827a00c4120823f28023f1438a88af1fba018c7d6871d26d61cec39f8053201e3dac76394ab01263bdc426818d287a18546154fad915e3f7409e80310eae565c807872d00c608fc11e8093109a2144a1e88cf0f1e24e4615836f1dee18541da81f7044a3c9c26f8facab2f22bc7ee8063027a00c43ab87f920161c0c3b785572b2d57768738068abb71ccc3c5558f80b2409c03487570902124c1b195d72b1e3892aecc23d2b65563e39982b70eae122424786750ffa202417d8e351c2a10dc8c3958f1c19575e120823f28020adc2408489091e19d445795d71c4a1ccc17d83110ffa461c7068e15086e13ac5408e34abaf0adc2408489091e19d4aeb85331fba1ccc17d83110ffa461c7b18fa5086e13ac5408fecabaf0adc2408489091e19d47e2873305f60c443fe91871ebe3e8421b84eb1faa2a0620d84e11501575670e85311c31574eae9853f0a823f02ae9ce210a763862ae8d5a91d85573e3d18fcca7cb124c2448241047a048c9f2840cab9b16ac74655cb9d3a3b3c77f894902f208147b981e1081e4f6aae4c05d00be17ac73b55c78f463f92ae2c8af1f7956263899588ab874f7419055c18afe56fe304850cab7b0dbcac855bb8f761e8c7fb55b9829604f473055b7828e04f472255b5826204f471c55b39096381aad8c7a31c59566670e8e2d0b363882ac4c57f0131409e3dc80589ef3409c39f873b1ef1409e81387431ee530ae031852294971d5ca2a485f847608f44e389cb050a27720c7cf812b5e3e2202cc18f1f1a292c3698059005e39440348493090203046158e110a7e150429c8f811f123e1402b80550afe0d8c79e8eb50a1a566416288ab297a217c36f87729857012c0238f811d6a14c429d8f851e2209146158e85014a08ec11e8bab1dc6080c1308b86985753c47c44bab847e08f431881f68da71be437d8f8100ae3cf2163c7210e9906d63a285ea80b3292c01780170032063c7c68e5100d2124c2408241047a1bcc38987150e223e041b18f3d1f3230ac70880590a7e2eac2f681b5298a23e442b884329923df4163809300c2017c3694bab9f1a384429f8e111e7a08ec11e8327064208ac5d581c31dc60f7416288ab297a002c1048f1098573e6479e8f81090208ec333848f0cea011c75a8613081617d41f88c2b19ae028c0638b56949701a4ac495af1f024dac0c78f8d018214c452554918a620302376c23f04821bb4a4855af8e26569e2bf8512ab33182c3048eb507e23e62ac4cf89031e1edc7c6552f8ac614bc558418f848208fc0c7952f005a01a427f8f8509fa3e04374870909261204244848f0ffa20247ce8f7d0ee20d8c17d95891eb210dcac7c41b150d55e62c68772aa5f01a415b848109260d8c37594b78e121dc29b5c23f048254ba608ce850b563e523a9c5ab1d091ce66088f848da73b8c5d58f58831f063c7c08e510926122436987330e721cdc7ca8f5907323e143a98e11008e35ba3a9c06f048208f429994952b1d1b4e0c78f8109ea00bc00b801900d2123c33a94b700a63cf4158870726d63e5440187fd1012461c7cc8f9d1efa1d4c3df87272992210c369556d9f0a166c7c454b780d24daca5b552585961dcaa5bc18f1adf3e5475a8f810902199c247867510061ff44048f990c263e747be84070bea20841f78d6e831f01a4249848100ae0d8c0c78bad1f124dac3d28f94a6d7005c00c848f0cea33f63ab918698233e242ce8e84975b15fc3ba4a4ba7ce3e120c7c4930912090411e87330e721cdc7ca83991f0a16acac7418d847e1224247823d03ee07fc1128436818308f44258f1080d312042498369149601a47c88e51031e3e0402b80551d6a012c0178bad1f1a3cf416188ab297a0d2c1588e11047633f442f8f8509ee018c29c83fd012630440c680c11081217e2f5840d10bd33f67c68e1119fa14e47c288af0f2e3e5267ecf3d1c2208fc11e83fd04020814ab681f51dc52eb602b8e5100aa120424983691e7a3e441a58eb50902123c4018f9908160fc440d8cda90bf3b8c74281272b51143e452808e87fb5664161418f80d239447c88a4b0dfe15a40c7834b1e7a0124708802f07fa50fc47788f90f26215c0298eb500923844017823f047a002c100820504263b8c7be94b703ee0bdc20786311eb2236c7c243fd8a7e14cc2878f8c858f04ec788418f8cce19e4282859300d239447c88569149612042498369031e01240298e111d6a0b1c7be8213175a0ff41678cd487fb3ad411d8c13033633b467b853f0a66190c7c694111f090b1e1888f8d0a7e33b20c7c6670cf214142c980691ca23e442b48a4b005e120424983691e7a063c02c885f058e0ff47cc881b19f9217e7088f3d0ad21bfc16188ab064e23dca1f85330a1f4fbc7c242c7845615a437f823b038617b428788f910860b0a0c7c23b1826011c75a82451e2101a6525848109260da433c86670f66399ca9285931f92569c714804926d655e403440a1828a158c59e40699fc201a474d94f11fea158c2978cec80d33f840248f530e0e0ac40238ecb09ea00bc11d80ad025601a47958245161e))))) (q (q (q (ReplayFast.packedGroup 6 0x19e411f866704822d1c2c6818d149a00b25d1c0a316652d1e11f824109fa012c0164a6b8912124c1cb8a27018a003c02c8e5d1c9a38e409c8375149a29469b593e6949b19e4333804b0b1a028c5a385b91689289e0628a4d144e12242498a4d072e19e45358481044e0d8c062800f00b2199c5288e490b1a28dc2b18ba3068633b2724c48909260e5c528823f0482012c9b5802d0dd629943c795929747167473e4a51847e09042978a3700964dac01686eb0f1e564c52483431745293653584810926089c1b180c5001e016403486790cce39248119027149a16345288535201714bc7e24a51828a08ec52880a316332db458c80cd1675294611f824114a200b2526c23f0482012c0168a4d14a308f44258a5106863c2a526c481091e14d48dd8f510c12182c1a1900b1d8e102c1f88a4ca04f01a43ab84810926089c1b194b6a047124c24490229c9314743dd8e63134614226acc7bb1cc529ae2408493044e0d8c03486790cce13f436d86e92af129561a18f42844f0314007805900d219e4249823f0912199c12082b7280201242c6936b005a06341138397144e2954a86959294ab29ac2b18a378b3a3a32513c59d1c71089e0628241047e500433c86670b1a0adc0078049005a063402c823d044e3964297884b1c89089e120823f056e012401694012a5e4efc1878f1b090208ec244823d09d23e8426f8a311412029c140885e831b13fc00784810476122411e8e5d1f7a158c5088a371e3e091414082851d7e27a454c822709d10316007823f048206347ec84ff018a280615b8049005903160628a011e4503167308059277e3a4c09580c4831b398402c818d02823c8a0c6c18d001e08fc1208f23140250047e0823d14a92806730800f00b2124c11f84810476090411e836300020d0c4e7c0a3014e312c0168a2714020a044e74c4b847608f451289ff0502273259fc3630ee529561898ff10a62212a0c6d3bf018b3d9c730800f00b2124c11f8481091209041cb8e9306ea26a44d3802d00920d8c00083431665003e2498489048208f40c6800f14aa3f6459f8ff7018a0e6409185ab1d2503160c68a551c42003c7ec8063155e0164adc8e61204e031411f82410572312c0008343060a3ea47248d59005a13f47e085332bbd35660318d5900aa14cc7e04e499f523b0cade850f8a1e501a6acc3430126069c427870727e63f04a0395dc989701640c69027001e0bec0624b3f967e01a43ab8059204e063400780c50e661e3c52a8e211fb2018c55784930912312c1cb959f1ecd312e0348059204e063400780c5175b124c24089a305f60d8a59fc18d001e29547ec8e2100b2409c0628069092608fc24082410a66268c7e0940106c514262848e5c955f08fc1208e492802338a52ac7bd00b1268e38493bc8a13166c73542d58cf2124c33784890cce19d4120823d073229520c8c59b1f99031633c823f0476199c1208e631c4a3fc47ee80312b7214dc27b80630b7a0b541a18f51056e50042c68fc518962abc55880c5005a014c7638191109e024a0c8d3c91076064428442d59cc638947f88fdd2b7216f40318537006219e411f823b0cce09044d18f51056e50042c68fc5189633b4558802d00a60b547638d59032a066c04887e90a11268e2de80630a6e00c4120823d0b36024c0d39007109e1b1c43095a51d2e560c09183931ed5003e0c6902700b257a47f8800f0f52401a007c059031a409caf48e251fe2398c120823f09fe2eb415c802d005e01a433c8667001e16347e285111ea21d5c38a95248a2314f4ac282a8801f01a43ab90272bd2398c120823f09fe2eb415c802d031a016424984810e2650041b18f5105620d0c3b980551d8e3894adc8e63005e08ec2ab851123ae05bc74b8b3f161e268c02e80ad2b4a064400755e9975a01a424984810e1257a43ab82fb06c61dc2af4c059031a1ef43d38ff6abcb579471055e790963c6aaf2c7a91c592016384848f0cea1d5c37888050ffe1552af0c09328a24a3aaeec0551d8556f676182131f5156de7b3853d1ebd18e60308639251d56d67fb853d1f992eb69f78bacab23509476f5585a78622e25d6c18d204e016411f82411cc638947f88f6b175a3f14a008320975b018409e80310ac614f4049884f109a4f243c9943f0d8e24fc17095bd1d2d06368138bad00b206343d39006aaff08fc11d805307f208ac0df4bad831a01645d695d6a8eb3dcc7b185ab1d01303e7d285331f412eb62408493175a0d8c0c68059181e0becac995b509120e7415b823f04820b2c016816b1351408e1cc959099c700c401b8e58981f12042498bad06c606341208493091208f409182fb07312eb602c95dd2b6e06340348bad2bba408c02c8493091208f4a3a8399073a0beca618e49060a57849df85d9181e212c72a8f0b1c8a0d0c2708ce2981f08ec11e95852afe0d0caf184e519ce303c1438c70abc73c6c2998f1eabc3120424484e8a8eb5784240848928e95786ac88059167305ac1d7c3af07520e9c59c43af875e2cca811c77500d10ebe1d78b42998f331c1d78d209e8357347de4ea19fd2408c2d58ea09cab39547d28fa11e82018caefc707034d57760c68e2d0f4e0162a16d42d01a5575e3d38e2cab1f232c170418d80d21d5c0c694b72b1d392601a80311c91563e034818d2b12409c02c8e631c4a) (ReplayFast.packedGroup 6 0x9247148df700fa387470680791c06382c18e82c311461e4c46d84250ffe38d2124ce112bae0eb400780a11bf6016440287570e661c24708878f277a0ce403c8e0300fa387403d8e0d1c2a24dc45988cf0832123c2448435047608f41b78111076a2c541248b26900b007c010873310091bb600f8021091e19d43998cfc875b38443dc8e2484930a1470340a1801e028470e80811c0638440418e0d06ea122407e8493072e0922113c73d2a19028637682271c220eb41bc8e2d0e7e0dbc28e84f71bee02b402c800f0022124c240848f134a0bdc17d8e2501421c6cad7954b29d20da4305840705ad028628e8e192baa02824d2c00f00fe380c6fb8e1100b6004433c84930902199c24783631c160d0c01d89a51bfe273c70a83272a52386440189a31c621014714859307da15a466a49cf847e08ec1158305038238942f6860b2baa44c470c49a580760d0c1588179106a228caa294071c4a0c1470a46ed8b3a38821d6c00f044e0b9c007822700fe380c124c0fd00b208f40b58e0704c22c92113c51d01fa38440078493091238341cb808506ea37dc02c823b047a05ac7038b11164a09141408dff04422bea050d50d049238a202cc059001e0284728813b025238440388e848143051c0a081351bee01c471c4059801e3c44722812b027a39e40388e06801f01a400780a10322016424984810476122411e8a69044e0d8c16682cb05921dac15b82f906260c3c9b586ed0de213fc1d684e9139e269406249cf847e090411e884b135e29ec54b8f15014e11244f143ad80d2003c05081910902124c113836305964dac16682b70dda29a43b586f109fe0c3c1898059091213a452983b3152d089e5348069001e02840c88059047e12241208227056e1c5402482f906260b5c01684ff139e4e241d68a53967e050406243ad952e0eb452949cf89fe4dac0c8823f0482273c52a80c5135d2956249848902be39e41cb9389018a3c341ba8cc6939f124c11d8489047a4e244d2c9a102be17641cb950d2b2629b450282871451268611d823d1332267c14289ac844f29a4034800f01420164240823b091208f45d18fa91096050411389a1068626944e78047014a3abc1228b0d15ea0a2c2778b16939f003c05080a90ca2177a4d2c34302be028c73e936b27ce312c2988f51134616ac7ab49a1847e08ec120823d139e08fc11d8241047a26845918b0f134a00b414080a515f1089e02c81410aae01a400780a103223d0c52a94f10076124c2448e8d2b4a219c45595451f8a0c1c1cb8f5f06ea089a7d4c069001e02840c88f1b00b2003c0508a691746155c01e8f0b06860aa445388632b4a3ea2813c0430e0e409c1544fa9a9e239e25d1ce450142003c02c823d10963ea4abb8e3927ba04d45d153dd801e028411e884b1f5255dc71c806901464daca8693e71cd616ac72e4fa980d2003c0508191092612249ee839d07324f947d453dd80d2003c050819109261224a7888af072e3ea61838b3e9747003c050805909021224abb8e3917460dd47268303181b13a41d74ba3847e08ec120823d13522c4459289a7050200b40528afa967f396473185311cb929a60078a690142028c2ee4a69847e09045348a6b8db61b740164a6980d2003c249823f09020904535802d0dd229a41898b3e94d3090411f8a6b005a1ba40348a690ee52c667ab85ab1cf929a6120823f14d600b427f936b00d2003c050819100b2124c240848906c60be458c8a691f7a2e8c1cc8fcd2aee573258cc49309122c6427f8fdd092612241cc90072aee16ac74b4a6989fe124c2448c0d073255dcac98a690a62571a606d36b1747124c2448b19a9e20e5ca864a6b80d2124c24082b70dd62cfa0c8c7130096569a062d5a31e35028600780c505722d1c0508e6100d206443ab86790cce163402c8493047e1204120830305f20d8c5d18a6b005a1b6c3b94a6b80023ea4240823b091e011c0518ec3080656841f58c0d01922cd2050c6790cce003c06282b9168e163402c8493047e120411d848f048229ac0a2830706060be41b193dd09fe00b402380a3014a100c58c80a10a76295475d8b0f15f2065459a40a19f8a3d441a180a0a7bb1eec7e28f511fba158c01e83430e0e50ec2979027a78650fa6acc5350a763ef2535c00f018a01641838d588323016453581911cc614263d18e6a8323016400780c514d60be428493dd0322409c62541918cf2016400780c50cce0ae45a3858d14d6120424982f906c614249ee81908a133fdc3d18ff0832314240c8856319da14bc29d8fdc832306447de50278686166c7ab4ba39cc20d0c0004a5594aa3962535c0c5060e003a4bec19912f9289e0cb8eaa831b13942708f14818b03140c69022844f2e8caba418d818a4efc0628a270902124c1138363001e016453591d71e3e312c0c64a6b818a016400782270902124c1b18a270cf2199c2c68a6b23ae312e33c866f0cce19d472e83431e8d29ae051957c831b2d1c0538c4a818b289c2498227018a003c02c806909120e5c535818d2b263574526803b06863924aa288a71156218c47b902712d6561a813c7130096144c2ab95a51d22012c5284e499d2e0dd47b54a4d9e760dd473e418d80b229ac2448493072e289c240822706c606343728a4906864f9c7a2418d818a016453581450912124c1cb8a27001e)) (q (ReplayFast.packedGroup 6 0x3b2c1078245011e213c43093f301a20b142ab83f1202e1c5cadf41d582fe400c0588ff5092608fc240823b048208f40ea816502ce38a4795884b0a7e3f24a0080510b022e8a0eac17f200602c47fa823d03a63f240ea80451c5214fcad541d582fe400c0588ff503aa3f8445790130e3e13fc0e98fc90df208fc11d824126d603c40c9802d081a0ce47b782b71d363d4c033837f008618420eac17f200608f40ea95aa83a701440e941d581623fd429c85311c523f2402281d38b0251b20bfc0b11fea08f49f7817f1fc238a40ea80b11fea05fc71493ef1fc2018c11e8e6700d20c047b7873105564efc74d8265024e4e6c0e942ab80d20c047b780b11fea4fbc7f0823d02c23cac425826581623fd474d826502fe38a2132c06f1cce08fc1208aaf0a66049c7e4952910125004124cf531d963ec4109808f109e21349f987932992505480b87f920390756a6d8fc90a6656aa0bfc493090208ec12083130632003c1b28165008a03c2058c1d51d361ffc058817f1cce0144124807714a109260bf8e670162014427e81d51d3614447a98def046238a401a813300ba09240c98f6f04ca3ec41558093109e21341bd93f30f26400ca649415202e1fdc80e42ab84ca3ec405884fd02fe399c028824903263dbc71481d51d36017409985111ea600d42a08b3720063bec3868865041a3b2c082808e84cb38a413285411012400a132c0b109fa05fc73380510492064c7b78e2904ca075474d805d026614447a980351bde08c4049837b062e400a124c1d5049109960ea851102fe399c2db849309020d940b9887c832708fc12082b9010600b2058c5111ea63f24383804309ea16dc33386790b16075474d82b102fe399c6f782310476090453d8125189638a429e805d01262804427885106724f249f9889f01f2538ca6282c5009a157c2ac84a51d9617c41f181990336064c41d80b102e63cac1d1929d06a2099445d82ab0d722382625c493090208ec120804502c62e8e1b280f894f716dc33386790b163f240ea8e9b0a223d4c0bf8e6710fa51b419c80451c5204cc29e805d14031c1c0218951a89a50ea0eac95103a91846ac7943a83ab18447c8817f1cce056411e81d5071e047a0eac1d51fc125460bf8e670b6e18447c8815910fa090411e807d076e0462308c5111ea605fc73385b7092608fc240824107460d94308887d024a055c7148f2b006a254403e8a01005a0ae47b78a7b166e475c77d8a55202529ee11e884a940314440bf8e670b6e124c24083a306ca21f40ab8e291e5608f40288fc90a7a212a4a8c51102fe399c2db849309020e8c1b2887d02ae38a4795823d1fc214dc425487d8cf208ec333824101ee03c4028858a8c2308ec3338241003255a407c4511ab5a14447b7861100b621f471485370a8214f459b8fe120063f2477d807d2a523a6c765813300660c44ad481051f6121f630880771fc214d418990028c2305fc733804f056e08fc12094010c2200b2288c23f048256b42888e2900ea0b6ca00861189fe3f242978fe08a2356b411f82410a6e14f47f08fc901065002124c7ff1d3507562cd901282ff02fc0bf8e9b03aa09242888f6e83ab07543088e290b6e19e433380bf0b2214f443e424983aa1844714813f02fe3a6c2db80bf12a2400c124830d00d1092603082d900fa01e4188824892a31844714813f00620184049884f279207542db86790cce02fc2c8896b10fb0bcc7e441d58c2238a4018813f02fe37bc1188f5303aa400c2a0887d1ede01843d08093296644a243ec17f1d3602fc288c07b00d20e2453d41d59ea614447e495ad0e1a13f43088e290b6e19e433380bf0b2219bc24786750a6e0754289800d1fc2254400880170e6e1cd43048d5e8a2318447148031027e14f428888b91f2223e418088571ede20d603080928c2305fc74d80bf048208f4038887d00d10b6e11f8241140105fe0bf8e290b3e167480988dd1fc105fe05f817f05b6003c04187fe85b70b6c41a8fb102fe00c405f823f0476075417a830125423d4c801884f0df64f249f982c511725324a1483dd1f92405c76580550c22071a41ac2fd02fd1ffe2ce8fe08da320247d842db8b3e404a0bfc0bf0b3e404c0ea92a128a205fa0eac5b70cf2199c2c885370a8214f47f090031f921c34289800d00221904948417f815a04b402e8f6f106a3bec15980312542213c42694bd27924fcc084895306ea3e4416d93d329621b443979003107607540bc87ff1d963ec40bf830d1ea505fe2db86790cce02fc2c888b929923f240bf80550a250b6e2db86790cce02fc2c8841905b610947d881d50ffe400c4b58fc905e6448c7a94b378a6e15047f09425200520d62cf90130b3a53bc7f041d3a8fa4a82084c2b310d21e4c17082dd02121b440e988349647191ca574b118d5e09ba587c5372b352bee008812294f7090411e807b024529b67c48ff7251e3d9a534c1d90fc63c1a52ac2090c71294e7c685391f09273e0c880771d1a14c474849a5875a233e2cf88058b3a3f921d6c6790cde199c33a8e9327f2166c74843a9847e08eca7242499ede3bec7f08fb11fea1cc429b94528143003c0508dfb00f6383403c8e03075a20141888e15083237dc70882491c520d1c240849306d2123c244843500b22cdc0888cc3075213a466e4805801e02846fd807b075a) (q (ReplayFast.packedGroup 6 0x14e403482311bbe38e43ff884f109a4f24a1e85230b4616a42ce8e612b5e338ca808e5894d7003c008806914d6338c0188e390b3a56bc7304a6b8912124c1cb8087001e0214391853900b6016403486790cde199c33a823d012621343c9943d0a4618545358e851d024a3c46d93f9081e1d5c0fc8a7b01a23a8a53dc093109a1e4ca0a82251d1129ae29c8723001e016c02c8093109a50f429186150f2612242498397010e0214034823d0b5629ac7ca8f590eae236c20780d103f23e74a0a82251ef929ae952879128e9294e37c943e9407003c02d801100b201a47c68e631d2e00c44d78093109a1e4c5018ef700fe3dac524c731127d280e74b800f0212021c0e5808500d216ac803873f0eae50ca4d3d459001e004452989a70a7226be46785371fe1269e7ee85410a7e3f647de95892b8d233e29c85332b5e3f1243ecc111f09042600780870106042419048659f1a14fc7c042658e564a3c170837f1d090426244800f00fa124c04183970102016c02c808700d20c9408482270da209947ca8f811eb23a147c68e510a7e5252132c26510ca3a743d18e9690cb1ffc426879310c22524a6c900690c33dac3fbc7a31ee5099603486d119c609943fb853f1ebe3bacabf89491d7622dca5e95a88fef09946718e631dee3dac724886084cb3a5c29f8e8c8213021c0078083064a01f4040805b002201643fb826502123a5c2a08e928213021c03488650a82574c7798e611ece46ec01880ad06ea182c0848ec3109a56a2432ce631dee3dac724803110c302b4084884d2afe56a4763426580fa0204041805b10c2398c77b8e971ed63924132486180b6020c040807d0f7607567498ef31cc23d9c3ff8031015a0dd40ea47ff812e4a8430647f79f1a1edc7c446d18afe0bca236c45908da07e2365c12302d91ae602a83a88c23167c71645f18be23ed2306ce4504123902156c2ad1fe117c62d58e888abf0eb446785ab1fed156611d823d0ab228c414d89fc8ab30a0c1478a088a23160ca3642dba77e055c0ae800e855b402c7ee42aba8e250dc57a4249847e090453541dd847e090437486eb0059074e2ce8e9681a31cec3c740b18dbe1dc204fc36f055501a60588ff500d200440688fc92b5a027c74d807d00e201e47f08e291df614e480194db0e1a54a4a748e672a963b2c80b81d3006217b40bc82051ea6068638283f10341027e16d8f6f2b5a03447e4806900b600440588ff5013e3bec03980811c523f8429c900329b654a4a748e670062049c0e988090491074ea9494db09261204247830d06220da42038836813f03447e48069002202c47fa81dd013e38a401a80311ea6399c38d82ac813f01a404e806903ba03447e4801101623fd40e98e67013e00e42af41dd81a23f240588ff50a22072c07e82db1ede03447e4806900b602c47fa81dd03a6399c0568f2b04c217c404f8e29010a1564426810906fe404c39e8b230bbd17c60588ff501a23f240e98e67047608f458682451d9601a400883a88ab303447e4806900b600442f841dd85b603447e48069002202c47fa809d0ab207722f8c08f2b5208042afc3a91d951566a6d82ad02ce1c6c19041dd80d2016c04e8e291e560824047884d11a20b6c0e580fd010a3dbc0688fc90022399c0b580ad077e04241bf90130e7a52bc3c786150dae07740bc88651d95144609281d31cce04a479542dbab5a03447e4806900b602c47fa807b010601d403f8e9b1fc238a477d85392006536ca9494e91cce3b2c80b8031024e081417d88811ea50aae3c982e084cb00c495080ad03ab042442640d1847a56ac034801100420344714853f0a6600dc8018fe1032602047b78efb03aa3d4c40488031f62405c1068419043d075603480811df6008400881931ede01f474d805b061a3e44368817f86ea083420c80fb28a20b72068c069002201c403b80731d363f84298900306263bec0588ff50926120411d824101a2399c0b280f106320d92068cf531e5608fc240823b091e03447658229038206fc306880908090346094826101623fd411d823d0d9609147c88169161901a6240823b091e05fc80181d51cce01a413280d11f920aac9df8e9b2b5a14fc714804700920c547658f531e563ec4201824502520fac58942ab84ca4efc0688fc904ca0754733817f2006124c11f8481048256b4298853f1fc238a427f88af005a0b6c1b58e9b05723dbc249823b0912404c1d0837f134e280c0638a4881a30aac71481d500d2099406883151f6202a41008241047e13f401682b91ede05fc80194cd2aaa3d3c80b8ecb29d63bea155c26505564efc74d42ab848208fc27e80d1005a0ae47b7826503aa399c0bf90030926122407e8127135e14e47f088af20260e841bf89a681a307547338241047e50047a9803b04ca012c02a8e291d960aac2ab93bf1d3602b4093805d1e56083c122808f01a2218c42844a5914a50a2155c0551d96012c714849303aa1204120823f28020dac7a982651cce08ec24793bf1d36049c1558717202e102c1f88b1307c72cd40668b548557090411f94011ea6012c71480551d9607547338265090208ec24795bf202e102c1f88f2b02760914589426583aa01a4733817f200602c47fa823f048208f4092816902c238a47958e9b155e212c056805d0a7214fc7f08fc928023d4c37d8a5100aa) (ReplayFast.packedGroup 6 0x3b6c0cc82c48a1316a4369809f009e3cf40288f810a1200443e1804d1d6a030c7be8f11041e025c42793c912f6201c7cc47c3847a04940a5813328d23a122d4c09f0a1216a43fb810909fe064c40a87c28fef01a411d8241024a052c07887f72786210a3e1c7c301252056034884f27921eec42147c380c229ea2d4c10909fe064c04f808700d208ec120851b81f20d7c1904509813e01a43dd850889b33d0c75d871506be0b5c1fc83248213027c034823d021213642d4802f006e00d4019851b0b12579a28dc23b048203e41af8f431d5e1c4c305851a8b53021c034823b048220543dd87c3024a03cc28880f112ea0ce41af88f90b52000a3e1c7bb102a01a445280630126213c9e487c312eb155c529860c8f87018c049884f27e64f2403480bf0476090407c833906be243c3e180012b5e3d0a452c069047609047ec85830a22056c07c8e9106720d7c02e8f4501262294487481580d21d5c008804d134e20542ab80e112ea4f2452987bb0c19269e027804d00a2004405f86790cde199c33a833901be25d49e493f3121e3d1c7a187c3028e3c2a4bac975047e08f442788fd01260254098814704023c7c39185230c2a4efc0fb8e73040a39da4bac241047a018c030805d1ec63a441c98118902b013c0268051017e08ec11e80f7024a20544278093012e018c030805f04023ef475f8f451ec63bbc37c80c32b163e9240ac06927e6205475d8f430df60b143b983f10e223f4240ad3c90df21f0c75f8f45018625ec7d288071fd11f0e37c84f50462018c3918093109a50f429187c3102620546f282b1128d1366034823b04823e1403184d90a12024c42794bd27924fcc4a987f7108603e4369949c9087155c2c185891f1250bc7c047f780d20ce41af890f1e79142611d82410a11136603180690476090409284d9005e00dc07985891f01136609280690476090426c80f30a2203c42ab85891f120ce41af8f81285e3cf447c85a99086243a26cc1250e4637a405f82310476014402786d31f023cf426c80f70672243c45188ab287a23dc291943f0a961a9c2df950089b301a42c185cb1f11042604f80690212049426c8f851f2a018c3fb802f0b511fde7ca85112ad916a63918de9017e01a4118823b00a2013c7c08f3d0b363e242c180f70672243c45188ab287a23dc29185a70b42540226cc12500d219e433786670cea04c40a587a327f23fdc2888011277d042604f81090b52571c05f8069046208ec12080630e46024c427884d27924fcca1e85230f4637c43fb87c31f9a13642c4890f119f0ce407c47c38d4e1be43dd87c3287d1fde6f886a7017e08c4028804f1f9a3d5c37c94e30f761f0e2a594f48c1b160c2c48fc08b5301a40178037006a1e8c26cc23b04823f3426c8f568213042404f8f950b5221f2284c02f0a1116a603d956d05ab056c9df4109813e124c244839902123e147ca85ab05aa3a12284c037006a3e0479e84d98b120ea61af80f885ab08f4ab6815b023d04260848061013e02fc11887a31be20ea4008802f009e024c7ab837b05a90ea63d18df100c202fc034823104760904add85830a2203e40ad835f1d3a3d5c01a837b012504263fb8f58813f003c2d4807b013e04244308f588213003c2d4807b013e01a408483a90c1a136401885091ca11366007805b00b2024c4268793252a1e0c007805b0e4a0164049884d0f264f4ca1e884f0926122403d839900f203f4008808700d208c411e8fe51dfe37c427b85230d4e185c0eb811f02ea16dcad784d91f991836007805b00b23e347318f6b200e00c4af043a9801e00444d383a9135e3f721d4c5390f85027e084800f002201a41d4809f134e233c3e18fdc813f16a40348757001e01e403d810900b6016404f860d1cba3d8c7778031012621343c99295298e0dbc0688fec8c1b0164007805b021216a403d807900d21d5c1d4809f002218343dc8e508c1b01a43ab80fd0062024c427884d297a1e4ca1e89530c1a3b7c94a836f01a23c1ca8594151e06201c773460d8e46148c35384f70b6e01a43ab877b046224e430b860d252a236c1b781d701a237d426c95af1fa918363dc8f58813f3f747318f6b1dee00c4398893d0126403c426809f01a10ea60348757001e16a403c807b0212280c30683a91fba3dac77b893d01a2403a1d4c1090b52280c007805b002201644ba88b7297a024c04b8ce3006200cc10083a91c7925d608485a9140618340348757001e01e403d80d112ea3d8c77794c71fd925d600785a900f201ec02d805912ea00c4049884d287a29ac3dd8f671de624f47ff4a6b9dc624e47ce460d801e01e403d805b06de29ac7ee8f630c1a4a52535c00f00b601645358e631ed600c4398948c94d7003c02d805914d6183494a8a7b8f763d62306c00f00b6016445b94bd0126025c018860c94d739847b380312b024a52501cb0f1fe214e47ec49759cc639047268e6f0a7224f22d4c1090b523f743dc8f848fff4e6c1738b448f8715047ec853f0da23ef22d4c109001e016c0088059140614e4535807f0b5200c4049884d297a50f44a987ff1d0a1f0c3d18e9c8f8701fc73b8e850ef61eec3e147ff801e01fc2ce85ab0f861ee477147c380b6007c49c89750ffe0b647bc80691f823fdc7ff87570f86542c7fd47ff85b23de400880692b5e4f7c7e645a98e46)))) (q (q (ReplayFast.packedGroup 6 0x1a404f80c3000600cc01b80630e1208fc11d848904820adc1af82d705f60c4407c80f10b1218340928ebb1ebe3e84398859d28a63a3477580791e364e2401682150442217a059c035006e08ec12095af19c63d0c2c183a88007018c0618069047609043ff8003016656bc2c1851102b603e4092833906be2c6450089a68167000c3ff851d0182030c04f80b30abe0bec15c80bf047e090411e807b28d200b409284fd03ae018c049884d287a213c9e482311fee37b47e080010e52538c38385230a96169ca7a41d7847a166c4258f2e816702fc03184f7092608c4244823d0732218440280fd2046047c03c81250126213c42688510f2650f444f843f14da148c2cd85991be23dcc77f82b303b6236c104861706e60dc420f81d703b202cc41d48058a3a0eb44d288051ecd000e3ff80c100d2027c38487570e661dbc3b8858306720d7c00180690b12160c399875700c61e3c1b789af072616a45008a371f8116a60a585a8935f01a42c485830aae018c4d7814b1ece18340ed93af29c526be0318093140221347af879303b5000e03180870006052c049884d0f2616743c78e7d06de0e4c0ed8f3a92eb3c6c5008f0a927f0084a3048cf8e661d5c2498489175a50d2430c7290e623dca3ffc06300b2024c4268793001e030404f808700d208f442586ed119e218428e8059001e08f40b7893f0ffe0eb2467c069013e003c376823d1096018c02c8093109a1e4c06080c32b5e233c49f806301260bec58c884f27e614741828e552992200c750493f8a3a51d4ac981da919f018c02c8093109a1e4c007886180f610fe797928f1e1903060608068831f50fc9e1943a8183030c21f8f85018214cc29b818e887f030421f807d01023b8c27f80c303263d64030809f0e6e01a411f823b0dda3e5413288b7297a218402c8e510062023cad482011d6a070432094ae90c313fc0c9808704760904a938f810a7a3e243fbc58301f217c6404835f063910fe27f80c30326027c034823f0482003c01681dd2a4e3e042f8843e8da7155c467443f9eb212242478735284a3e7421f8ee3084a2a0a2f8c7090a7a3e242c1876e8187027c008800f00a201340618f810be214cc7c288af1add17c606180c08a37408c3a940c38022003c027804d00a200bc04f80690a36218436987f7127e0c1406180630be225d44d389491631269eae68fcc92eb0044007804d1d9e16ac73949498a12084ca5f88aa81873ef475f8f451d223e943838131018524fe008800f277e037c070877500d1234614f8293170d229611e8bcb173e2f745348bd691430a1c5c647f78022003c02888150b061fdc3ba46d3813e004400780690e121b4a430c861013d1b4e3ab86d2900b018416c8131012621343c9928f100a29b2432c011001e013c16a48618022003c027808705a91fde06f87f6902b2054299853d1fb120567de85371f811fde2c185dc8da71dbc07687708a3710ac04f45098e0e501226cc4d915fa065c58944d98336066457a442b80224fba16ac8090639042645188d103c1027e0438069013e042415a886505aa14e42a0853f2ba618347de842b0022013cae1442b89fe01a411d82410326144407c8f5f02b60ce41af87251d1a3d0c49f80351196243a16ac109013e01a415a8865010e08ec1208fc50a6614f47ee8ff109fe160c16a81930a350b562998fdd006e124c2448011009a0b54acb8ec7200e4f9474b839d00ba10ac0478639109a3dac468874527aa10bc2f58615081e54d477b442b840208145d58ef686f7155c45042d5824a04c49df8e96821352ac04f808700d208ec120810909fe142416a802f006e00d401981930c1a136407c881506be000a16ac5090212027c034842b06f61b4c16a837b09fe14740c980512b891b4e04f8109085613fc369819300a2573c7c046d3813e0424284842b06f601a436988151fee1e8c7c446d39f023d7c3fb80611f023a3409886d30125205638994fa8da73e04ac9881486f701a430680bf046208ec120801100b6020c03e80f928da21841af81252b5e3d0c0498deb1ebe0dec746442b8a12042404f8069092608ec244824108561b4c008805b00fa0e5c4308583044e144407c812506720d7c0498a011e7a293440a48619f1222947b346d388561424084809f00d21b4c16ac2d51ece018443042d58926122411382d5072d21863928860914b3a4c09895811291218603484930912089cac183968da710ac284810909fe027c04386d31eb23e240308861009e0c82430c0690b0608fc11d82410a2200b407c8125056e0ce45008f3c8da71fdcac986d300ba2054421c131012520564268793252a21823fbc0fd0da71e8c369442b8a12042404f842b0fee049404193bf1d0a04bc78847f78f86020c09888148f87020c45745a982623a4a215c09f021213fc0c9804f009a020c284806908563ad47578ec30f46160c767958d1ce6017450083390ee910ae084809f0df2020c28487c3109e21349e493f30f262344a6288af010613fc0c9804f0df216a40268087092608ec24487f7073a10bc19384610856210c79e82c503362e3a421c7452b92020c3d195cb0c2a4f5240ac7f70da61e8c74247f781fa1b4c3d182d51f111f0e3a280830126025c02e820f2b92563436987a31e211b4e33c866f0cce19d49fc82d51fed14263dd85088b53) (q (ReplayFast.packedGroup 6 0x20243ba91d91c6209842778e1509ca0fb4643409f8186027c00180a100d20ad470c8e1100b213fc11d82412ba6160c0ad8dfb018a064c07c8e0d06720d7c9528e0b1162010c9f9890e818b000c70880c500b1030e04f8003014201a415a8e1100b2030c71295d30a22031600888af2b61030e05084ff0856064c0c682d4813f000caec4059800601a411e81d300b2028415a95d52b6501660e98069047a027c02c800f056a030c4258f1f1e46167416d8e78818735647ec85311f81016604f81d3018a01643dd8fd880b3074c04f8071047a0164749853503b901660e9809f018a122403a849300e20e5c039805b031e01a411d8241047a08c40b7809d00b204e415a80f101e606347e083390aae000437c80c2846313dc03485310a6a3f047b38ef30e26511415a82b3254a182c73088b1272e3b0a0b7c09d27362d12062c0710e71027e0c781d3013e01a42498489032205bc132800f00ea01c41cb8231018a3e14a488f80818b01cc03a80c51ec6397478f8eef03ab1c940ea423180e208f44e781dd909639e2062c07300ea07740628f0d06ea02745a241dd8e4608f44258531167e3d7c0ea8eea83a7027c00180691f1a38947ee818f03a605bc1328f27001e398c03a807100e63dac74b8ef703af1cc40eac0ad04c221aa0e9c09f1fba000c71280691fe2074c11e800f056a0ab47d641d380e2074a0c7c011008a003a0c6c23b04820d7c07840c38086063a059c97b07e24f3204fc00309021224247809f05f6200c1838305080a38447188e0b1c2a13ac1f684e11aae20946aa409f80d2439c001849309120e64059809f0022016c06180712b2606340ea809d00b2124c2408b3306260d8a0eac0590902122419c809d063630320c6c069013e004400180b300b6030c0b78071013a063433c866f0cce19d47fb8fe50b3a4fe20c6c49309120e640ea416f82ca1442061c00300d208ec12080a11c5a383415a928f1c325664458858327e603e419c835f1c16030602187072875027e007809f008a219204fc069001e1c2400181dd0ede160c04f40b39c223e147ca851b1f0a3e540388752813f408c43e9023092612241cc800f047e120412095992b260114277831b031a297c530802c800701a4061800303ae027c05980c10e12021c240848905f60c14275816f05d601ec03f82e704620164a2c8b38846319bc3fe86750c7a120424484eb056a205460785830bb61944af1818d042a22920b7c00f03ba1dbc15a8583102902ce034809f010e02cc37689a30be2003a059c0690186000c0eb8231092612241cc80c1013e021c0598815056a54a4007805900b607540b7807906e622dca5e8371006200cc71e4373a51e29b429b8f6286e30dc429b8ebf2b523bba1b8d5d11de5075611e811f134a0eb42d58fd8816701a4061800303ae08c4060809f2b5e02cc13281d50a663d8c31c95e3042a20247d24265824a144402c41d59e82408c03c81d484633f9429985371f9a56bc7fb41d7813e030427f80c30326075c007807d00d21224249839706e2564c02c80870902122440484eb02d606345a141d78186030403481d7024a052c09885111d2601f49df41d789fe030c0c9809f010e08fc12081d700fa00b415b82d483af01a427f80c30326027c2498489072e0dc40618069056a027c118942503ad08c6034803701663f04746859f1f99075e27f80c3032603040018069056a075cadb95b50c7208c429e859f1d1908c677982091e45075e03484ff0186064c04f8087047609043fb41d59ebe3c6c7e68a551dd5000e06080c300d2027c249823f04761224120823d03aa56bc059800309fe064ca6183971096089cac98a65005a016c04081d70b06144407c812506720d7c4ba41d78912124c1cb959314c6299c02c8093109e21343c988690f4e19e433786670cea39ac7b993f9252e3bfa001c069013e030c0ea80b32b5e000c06087091f7a075c007805900b6024c427884d27921e4c118807b1ec64a3c7f287570e661e3c1b7876f06f60b82118c66f0006199c33c867500d2027c06181d52b5e3ef40eb8e5d018202cc02c800f00b6024c42793f305523d1c4268793119e3f9413282fb1ec5075e034823b0482160c288815b01f20494748835f00ba075c7a241d58182000c0ea87bd1fb1075e01a8093109e4f2411d824114021b4ca7141d583aa030c04f8069047a13fc0c9952706e608c49df81250752579c27f8193048208fc01682b703ae08ec01b8093109e4f24ac186c7287e155c07c8339140216f400041d783ae3d7a1d4c06100be5642118c4ff0186064c118806100ba3a02118c48909fe030c0c98493072e0304120823f06e600b415b81dd03aa027c03495270e6e1e3c11841d78476090479d81d70da628021b9c1d5013e01a4a9384ff0186064c060849304761224120805b010201f42d4839706e2564c118835f062203e42ab8373006e024c427884d27921e4ca1f8a6d0d8e0b84740859f1ee50dce7758f5f1f9a3e84395945286e31cdca8642318b5208c43d48fc114da00dcac04231847609047ab8fcd006a28040498339109e03e49e494e683af3cec7af80352b2a538a0eac0c30182000c007805903ae016c0108fd90326020403e81d483af1ef40604003813e000c018803303ae338ca948e3c83af01a40018035006e075c15a8f4283af) (ReplayFast.packedGroup 6 0x1974474856e884303dc86e4269939e31a20e4d49f0392338c1348a6683eb01e40fa434d9e2e237a134cd1b096209a467183ab069a0f442028407057e062c4e78d09190212ac42d434d9a360eac258826914d20ca42108d8f09820d344088dda869b031c2558233111a062c12588851116237c45f83cd15060d32534cce31a36273c684485b8652216c125426984d213ca533cdb11a52339c34883a51b32040c5344a658ac21bb24b7c4c912dd09a6258948b04d1297e26893908843031c19483ab084119e6256867912fe1482134ca5f04d2338c6488a65074a273c6408cbd1bb603fc588938f117529966718baf1a1230546858b39112621cc2ca87db1a01297e2588ce314ca13b21c0c7830701260e20888de84d312c4a4587cd19c609a44c148bb90da29ea134cce307563244666826914ce0ca452f83d1139e31a46ed8cbd1176320425580ff1669273e66683ab139e209463549cf8652031c210c8a5111622fc4a54269999a324453383ab04d231a46ed8cbd190208cc25587810d5e03fc0a887b1084109a66668329192212b46d983ab04d2221441289ce999b3424557c8251a15216e530834c855b224c44b885b118e0ab2532c4cd155d260e6a28c1f199a299434884af0eca223c4c14d1b981e3512648c4c7099232fa640cd09018e31a25c3cc6b018e342a557cd451a3632045578a6494cf21b49c78a67170e376a533c86f10e621b49c78a6712f6273a52fcd8f14be3644648888509924e3c4bd41ff845e19240ff451b8bc61aac28d4de5865e0edc1b24aaf89862aba6e8c68b1ba1377e34584a11ba3065c1264d6f80e201d41cb4d5f832e4e92371c6e30dd21e2a6acc0190056070267ec4af05b5338e67184f299f712bc9cf4ce388d24d1a670c7e303a2418a66ec531214d260e4c1881e998f09ec03c93909987487c88a837f246531de03981f4989712341b14c39808a02a2608c0130231303e4128d46981b20946c84be380e607ea5d6c01503f52eae023840897471e046ed40e981d20d8a0f9c7f303e610e20a9c5c502a52e1e4bd8cbc96ab51743ea4b4587a6101259fc78117c52ce663b897b199922ee9c788c312f632f41d482d9278922360638233111a0d3415f840308120f343ed88df1ba222142ac488d846622ec46088df111a0f342ac84070fb6374259bc7df0ef6208a440c88111152cd645d81510f624e4a599c7d905a2102258cc6491bad196e2e589390202221a134d38f01fe09a432d826e961f040421f4aaf8fda24e2541c2bf080929ee2e5815086d7121c1b54a6d8cc24c8a535c485080519f633e939c84d308d49c788c304d2237a4bdc6af12f5273e68588a518d50d3e3b28329069d03be07789ce910f221c44b484982a221244604a698b8a2562533cc77114a301a532cccd114a307a52fca5f19c116be2e2851f0b5d298e263826e946f045c51b493381fe131c4994a61917e222a52fc8a5187129569c880b511d5154e2a988ea94a31b54aa14337891a11fc2498336949b123423f8404946f04540164a0384f64e9c0fd4a018eca33ea20fc7d910150e063bc84c717c509a61c0841f04d122064868880939f1a6c12e49af835600b24d2d381134a096a19bd3b3066e12624d3c1010a21269602680f4934304fc86b497d87aa12624bdc0ff04dd23ae13d939100f20472273c8eb09cd25d601181fa92730404356826e8b331a642cc48818b7e4dea290c76911010cce199852092671aac13748ed81fe073413448cf91360eb20ddc4b9037522e60ec86ab04d922963489540913f1fbc3f886f09103032c1a8487f87a2433a43ec4b927010416035810490d3130c8404341898e0d02432c03f110105fe030817e87fb00ec1fe486180c2514a295c0130a55217e268935c858f1bdc163418d8e0a0632428c4a912f920ee14c956e84d71aac1354837806656a240ac4b92425204e2539020801700c40054805807e501a3ffc03b11711fde02894d680cf019ca79417b846e05ea3e0c81312651d4e40987c08e73081ca7547358956169a127c4af049d1bb602194e283b701bc0ed46d381022eaa020c04112f509d603982748cf312b49c241bb8d3206ea32fc4ff10fd18e603689388c231344895460d847623b213ec23d04f906ce25a81b28be3015c41b45a989a255722d3c68f2ae516669c0825b016a06b22cac689032e12bc126455f85ca524a2acc68b2a810b6e34782da8a37505c136451184de0cf40a944dd8d56073c136443f87622562215c4d309b90eb62a586870cbd0ea60f384d50869093e348824e86f7174c0a8437380f651fa1b8c69b04b50b6e064824e855b10441c042658d4e178caaf86208463018494a41dda7924fcc2ca41d380861c1ca62419380e605f410e81fa831f1cf43c5418d87e20b120b7c7132b81031618484068187106417140b38afe1dba050c5591341016638380430165000e001805900ee063c528409f81ce1dba032c0a9045a0c7a001c0031c220284034823b0482027c71280651c16013c1af80f91346160caf2406580b2000c04f8e252986000c03480590186027c71280c51c4238440508dfb00ca268c3084065a84a380c0328069056a3864021870709fe0ce406f943b0326228c706879329e64a3c3978e2d1c6a1bb439a40c5a84a380c70880a109021224247823d2986160c4018dfb1c0e))) (q (ReplayFast.packedGroup 6 0x128e14688a089431c4c28643d387a6102a24fc4a1093e128c60b412d930a04b486d812720dd04b60968133205926860dc826c930b446c866813f206d25fe88a8bad245905160a290db027a41ba0a2c145029640b2153d22d1342419a14fc6e10a2d0a4e1539539053e0a4c586437986f20dd4912437181ca0dc24bac72b12bd252600d8974927f1aac0ec8270879b03343b383cc92371c44a96876e91d312d488448c7806e25220e3cc15038e1bc2460c071182202a20f7c46305ca07bc215481580f207da2d4c71505ad126e03f93da83eb147c8a34119823207d2237c46b166503a616580e887531eac85a434da87240cc0a09088867b004c4bf42698026004408d41198046007408c41c7927e009c08c41b189e6071c13481b0838f0d340e38ddb1a160ec43b281b10366374c34483a9067a0ca4a6f8d46875311cc1d4433d9bb60cf44748350875306cc6e987cd0fa220546b941b1838e06c45fc8289197e346c1a6c1c7036231ac1418295197e2fe426892b3038e06c4635829517f20a0c65f84d1295235cc6ed8d0b170e0ec41a6847319c50d3668587650d22351c19483510fa2193c6e94277894e1a2c48d426988de4d1a0e3c1c709e507960f2826883cf079c14d828f180d079e6228283193d071e0d881c703ce209446384731401079e0d881c71e9212cc27684d1099a209465e8a0103ce363a0e3c98508e6071c4c281b1104a32f41418c69096a0d4c2768d8f099e079e6a2878101fe262458c41c7930a11cc0e3898509a252a42d484ed09e2126c25a88251a1235c46348d8f1bae08cc0f383bd1a89079e194834c838f261426894a9024a11740f3835304ee13c423e84b50752230403d811d05fe004c01181c7045d26160d88985104a28065fb82891979263e2328b70930b346c0d8882517ee0a5463440ef897603ba0efc4c503bd25e607f8510919306544c748c5a7c22612460c3a9071209da1c2c3d7070922f615994ad05bd19763a094408aa719ac2a9455f83324e92254c4b51afd0f96254881e870b118c2af434f8026008c0e241f38f221d1a0d8c1f31a5206c427941ffa77a1d5c46f41b188e24d1c0f984b5099207fc66681b11bb6351419481c8836307cc25a84c9199a0ec40ff81b1101e303c5ec84ad0652324407f8385140220941a79413067a37343d28c0d103a032c1e7865c870b07cc25a84c9181e32446668329095a06c45ec880f076207fc11a8765282630341e788e925390d3e3b28329095a203c11a9289070a231446488bd12f222641a7826f07ca23026c8d3b70a3134a62798d1b896a1344680c47109d928063b18a0099030b9423083a898bb1e7c9174c1f86c61d5c38a876e982b009400f8118966f008c00e811c955f154433d4427888a109a533c3d9086d29861db82e509a64eea4e7c5e90aa907ce0f984f286f7008c00a80f283e751ec0f941e387560dea0e4c3ab0391077e3548a668013078c00481de931f066462e49858a9616fc2d940ed859603b41b3494b808a03ca46fc6d50f19231e1e184d1096613ba45dc463086d169e0cd90d0838f193c0e344c9899e4f8a0e4c4c70391130639b86f0891b11f421c43cda72629842d341f3879a34240f98cbd19020ec42468db1097e196a246c3cd03e632f46408ddb1a120ec42608d45091a26bc6c7448d89961abc1de84cf05ca116c2468899131a13ac23e847f086e2cdc1cc44c1876203fc45d938f1622376a246c45b077a132c3578b1104da03f40e58383870610aa1e6c9cf09e6339c68d4383891a157a10cc219111109a61eb855e83e707cc279424b871e0f2a0f9c26918d232040f98d8f08e2092c6718d44849734240d88d71094e08cc194824b0b52375c6ed834d89821e04354898e8497130468483291ae20f3c253823317ee11140ca824b069a22120f9cc69190211c46848ce31a8a231c1948ddb036235c4253823309a21e040f988851176092c07e819504ee2fda0f9c4c91022261446188df07060f3416c81f3182a10da134c47119c609a455788a5111622fc0638d1b074a0ca44a5426984d2307a673c3bd28f1338e1de84f09273132c49c4387870e07ba60ac7df1bae1aa4411424d894e1a2c0cd824c9173130c45c4bd9904a35ca5d6c13320cd2e8e3cc90de818b03142054b3f966a2eb407a4b398022070259ac01b002203d2588c4cb162106c623584f3036212c45ec4a8380fe0e8253dc76506a129a638a877094cf1f8c41149af8202172c44389ae83e307c40f5802c935f130c49c497d902e25f20d8c46b036125fe008811c92f7225410cc08b043123b60dd84b904761a6c893860d0a5626bc43e41f389aa07ca463cd09074a351244bc4d5086d0e0604081fa86a312b41a8897f103d06c60d884f2867b376c33c8dcc855b0ca41c041c981fe0ab20d8c1c90972522c0d881ff9b6632f20d8c1b119c6072425c8ccd1a3607fc27642ad967e25ea0ffc0ff2916324419483a5099a0cf444b88c7070a2e8ca458c91099a0cf407f8329074a08d41008125101e12b460681cd055a445c8e08079290a4f6412a41b189e2220c0928ce3039212e4a4581b106a6449ca0f94a9090a100c167830b01ea006c01181fe91d302fc9e34815902a1214a5448c18caa207a446c31f064e01d49ed433d92f623b46c8414f867a053a42dc047038119761a8929d1182) (q (ReplayFast.packedGroup 6 0xc2c17c830f01a20b7402487f11c16547c7a786330c161fca705c0730906122c2488e2504463d3c3198e0b086e13a49ec8e2d0a623e9c7c38f651fde3b047108f209c5b120c24584e9092210dc7eb8f611f463e0c75e8f1d1c43106c71047f18092122c24887f1086e064c1118f4f03f21fcc7058e259c4a14d429d8fbe9c4b3f6c2988fc29c1719b4245815f27211fce70a8049092a120c248871b2a3e144ca6685ed080e0b5c07383690ebe0644712853520021fcc7058e2d1ed23b147fe841b0f7e4f4c1f789629c4b3e1c3dd8fda8fe31fc46cbc7b91f0d1fc629885350fe222f4687c7b91f051fc63f886d500921254241849103261fe420382d70f723e0c7c5819129f60da23f9c6f50dee37fc7fe819120310b76068830f06160be418984950906122c2488faf1eda3e3c16e8d970fe6103c20d90111c4a1cec1cc900906ee18cc0c98ec90ff213ac806840709c20fbc6874e25902e313e31987f48fe73db47ef88db116201cc03784f705663ebc024866d0916124471284370fe21fcc45e8fc70a5e3fcc1118f4f02be059474c93911cca07dc056803d189d38967b68fdf11b622d49108f8f1e52137c228844d040208441ee8ec9032605f432081c49b2f0c4c17c8f6d05ba3f7c185830f1f5e3be449b8419116a48847c78faf1e52137c105845085bb0c2c1898f8f05f23db418793f105ba0ddc1ba900923ae3a6216ecf6d1f5e3be420c8491091610d424a8d9723ae0e6416e4d979eda3ebc77c84190922122c21a8495072e0b767c78faf0906122c2748f2909be3452068c3131c4a034471c8fde81a3389418980d10f260c3c7d782f91eda0c2c7c782dd1df250f4037873103b6236c6c7928f00ce0dbc2078d970c2a1e548044e3986260be4185830f1c4a3e3c06887931f5e3db416e93f11df138d63ce900485bb206403593f508324a3c38e82dd28c64022718cdeb1e1d18ee3a0863b0fe9365e20780d1287a0c3c1858483091619946cb8fbb27e213a478c8fa71b1e18543f1819304464e046ce8be7052e314a6cbc0d10f2650f4187830b090619b42458665282a3a949f884e91e723fbc26f8d8f0c2a064c93b8ed5270208445e980a7187a29541228e7083d3212c6ce8bd30fc607a46cb4e2d9ed201bc7ed4e2585f20c3c18580d10f721e4c7ad8f7f191a3b947128f9f0836236c9f88f869c4b1e4c7bf8c8d1dca1e4c21e863304463e1c0ed88db06de103c3ca8f970b56166c7438f8b02be06f2068c30b05f20c4c4a680d11f1e38947ad4e298f423e2a712c725173a3e6c3a686f9299a3e0a16fc7a11f0e1cf47cb40d1861e0c2c17c8313091612443dc8faf1eda0b7c7ef806f01a21f7c49e841b282a10dc77c88b7044623fc6c7861503263b247d78483091613a47948e2189be08445e54d179032205c15b88bd0de23f1c38c80412019034618982f906160c3c3dc82df1fbe0adc80880d11c4a1cec68b8e209c4b12542458399201216ac2cd8e991fe601c40af811d016a39947d78483091613a4794814109be2d0a710c819102e1bc47d78483091613ac2708a969a2f0c4c3dc87150f664012068c31320220be47b6881906de0ddc0689008917b206440b82b709fa1c6c37842df86260b7c21e901085bf0c4c17c830b061e38847e384f509fe3db47d78819102e122c24882b70fbe1cbc20d84371a2e1bc437987150e32401480687bf117a4024a318f6d08361cbc03b82df116a24d4a0487ea917b0ddc3aa88bc9a2f3db420d849509161cf468b4e2189fe3db47d78819092a19dc40b84970cda122c3328491056e1c6c32e86f1202210dc39e841b1a2f0e6480483771a2d38763d18fce9c331ebc7b84e158e461c947b24e118f463f9a706c7bb1ff1382e7d981911f55380e7ef8fc70a66389a6ffc6f90dee3f4a6fdc73100ce232c0604df7868a50ea6fac01b0a4937c6296867a9bdf1d9c3b28b789bdb1be4298949c84ab12d412a4219832e08646e842ad820e0ab26f5c27b109537a635984d104f5376e0e6941d088a25ea6ebc0370dfe53126e9c48f091210d26e6c1250bb922ce03395a510c622ca003c007011d36ce01895129b3300d40494091806204ec0484d8f8e62517a6bfc001262e35ce1f891929a8f06c45c04b39803a2ce26a2c4b1166613b2694ccfb0fda09b2685c8130fda1372684c737295d09c62658270970f2e1c29f853925a514ae11d852a97b30a2c5ec493f898624fa0f2c46103c9273e25a948a831b00fc0c6485f8966217a41dc4a710750f6e1ed89ce999b124c001875f09020da265fc03500010abe03782ae837b01e40de436d80f20db265ec74f230d1866037861899230204a504c6b88f610e2608c0e12a95303e32493d681f3006c00880f88d471a8c352869f19753036304840697b312fc26e4a6381fe298a5d6c01b002203c24bfc7450de104e64bf8139206e052c88d4b87a5ae14cc9704b71a116421429890869667121423d8404963315a486d4a0183020702153c2b7054d0d362589464817302e424c42a785760d920dbc345068643e20a2c1450a290536341867f1b51051625c81b700a209520a1c145069a50e40a1814d205d05160a282a6930b1a6c2c548d1856e0ae419144a3856e128a09cc97f026204e483748a18d061a1433f8c5e89470ae418e42a5854a128c1528b9f05322ffa152c2a511a1) (ReplayFast.packedGroup 6 0x205c2458491086a0344186802f1c2e3d747d78ee90e4a063c7dd85270c323e8c4b4863d054a3e9a31ec72500c225344a98793287a52f446d852303a20cea30cc8bd0e763edc33682b709fa199440c8677092e1c6c32e8fa700ae0c347d7859b1f561e5cad78fb28a4f14fc29c8fa31f4e1d0445e418f817a00bc70b8f5d00c23ba4068830d1f5e120c24894c7116e1e4ca5e894d031e149c29f8fa3088617c4606951e8a4f0b1c7dc956b1d7200cca8141e78a7e1d320c7c0d1061a00bc7d780bd1c2e0d5c7d981e70a72063c7d341e78fbe079c0c7c18f0f2e3eda149c0310dea5672131c569287d00be068830d017a206440b82b704c61f7c149802f1eda3be4030841b0e5e544410688b5116e529ca5e863d1f8e00dc04a8e0309fe255c1ee852711c60b3430c86f091c70e7c16b900d0daa4fec4a245278022014c764852712bd18f61868f6d2a2222dca5e88b5294e083420d87df117a18642f883dd12ad18661868f6d00c20d541db83c51cca00c404781271d3207cc08f807d04be4fa430a8008805f0344131802f031218643cb8f708c33062414980612a2222dca5e87971dfa08344ab83dd0c320cec7e54619831217c41aa8e690062023c09d8f2c85bb3da47b086d11ee100be13180d10526124424584350e4206240178f711dc23dd437a86190e9a2534a1e863905b9186629c82dd831e3d92017c1890e420184a0a8793129a00bc7808efd29aa14e40c78ef08313206416e402f80c250543c9894d116e52f4390820d12ae0f740c48413012a002ca6a86f3005e0b5c1ab83551cd10626106895707ba0184a0a88b7297a0cec29c8189031e3f3ca8f84430c123b4439c9024831f20640c741898fbe19b4339863d1f7e547c2f6860b0c120622149c30d017a389c7078e050e4a0a4c2278e2f0e7a387c49e861d0c31113e40c87971c560b761ab8a688527531c3c9894d017a206440b82b7117a386c6f68e1f09fe1bc438a8e2b0f2e1e2c717426381a20c34248848b086a02f440b826305260a9471b4293902e0a4c7bd82a58e820a92149c06105ba1d048088f09191a083445b94bd06763f5ca8f860b0c120a4a19dc53f2a750b7603084ff1032205c15b88bd0de21bcc16e833b054a030c784433b902e0cea16ec81705ba0cee152901085bb205c29f8fd7054b18bc3fa426381a20c34248848b086a02f440b844f117a098c16e82a51c061fd470a861506760e3629c853f1f7d0cee05e86191c3d098e19d838d11c6389c70782631c35238e1c6897111c50e3640b8ef91e123bc47768e150fea1854291838d1bd925c620c820d12e224dc6468fde92e3205c45a88b7294e52f4a6580950c2a00dc3fa8fd691c73db47708f651ec208343e7c6f911c5113e05e833b01a20c3438e844f1eda383c7708f651ef614e439d8f750f9e52f44a98b9d0ff23dda3e7c20d0a72002c04a8e4f006e3d842cd81a51ed1113e38e80bd06760344186844f0e76404471b8f091fde14e4646820d116e1e4ca5e894d001602545ce8e71006640ac1aa956b1da9113e05e833b01a20c34248848b086a113c20c87ce8fe3182c7644619817a389c702853112be386c2218e00889f1c749e98793129a22d491086d5061a02f440c8a810f9e18641b783b70ee2113c4b88e271c5e1e5c715444f8e3a02f42278e2729aa38aa227c6d50e3a08344b387f1089d2a067ef879f1fcd186638e93d3116a488418680bd0c321f3a4b8c0bd041a14e42278e0307ba17c23f8c3dd005e0b5a3e7cef90f3e3c0230cc6190f9e38bc804820d0a7211446c088291b051f3e3c08d930f3e20c4713820d08a1186668e88251a3d034605e83250e9e0adc248848b086a02f4192870f0ffa206440b84830cda19cc45e86f109fe18f440184eb01a20a9416e86191f4e2a047c346198c3214cc7768fa31fa618744a246199c2e381420d861d15150b7671b8fef0a663f5a152ce0f1eca14cc7b041e79eba3ba47d3893d1f750346336867309fe18f4248848b086a2a1c55c8ac30fc63eec7bd84191e1102f618580d105ba02f421e81e7117a1cec3dc8e0a83cf365c2988d0e817b1fc416e80d1061e0c2c17c80bd03ce365c2988b1d1e39079e33686730c7a012424184910e36547c28994cd0bda182c20382d701de079c7dd8f7b1e120a4e76a87392055079e2418491080e3854245843503123d747748fa71d723ee4212861d02f218646a58195186d062670a81891dc23d947598f77083a18741f78d4a8313106c0c48f051d523bc437b83ef0f7e258c46d4189991a22d449a81890c3a3fac39c8ec08313106c4af8d8b1a961fac3e78ed2817b01dc3f882dd01a20c3c18582f90092120c336848b0cca02f4274827b03ce0a4c29d8b1d0e36510c2219381054a02a43268188854b01dc05382a527d218fc4b842939dea3e2c7b482931f552c767768f611f463e0c149cc8d0832082c26f88d883cf3c943dd8f12817b01dc3f882dd061e0c2c024866d091622bc05e80a904f6079c78987a31e61079e2458077090613a433295552702062432392a883130a4c0f38b2d16ce0a1458e40bd80ee13fc248830f0fe20c4c02484950cee120c3328673056e029c0af816504b602f40168189255219040e18401101525c64b88c0705160a046224c07993e0a5c6034e0b8f3e3e5a3f8c6cf0fe11fce3d18ff88fe3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cf48048f8f092a120c05f83690da21ea47f9400b817a122c248802f01a2002c11c80c5064a3db40c4843705a23f7c1aa951f0c12202a1aac4ff0312404420d88190cee205c33282b71f8e0e7c166835706aa0edc37890050b26399439e85691a3240243c08d86873f0204808881708223b2443b839f201a005416782d30fba193c32081fa882305f4318822107010e7e109887712ae40341ee839e85a3034400580c51eda08e401780bd064a06248089511116e52f4030851d05a23f1c701803708210b46062800b047200bc06880bd064a3db40c4851d117a1d1c16883b70f210b4680885f107ba0e644ab418985a20622209c59b1fe50b461688fc7117a1cec3cc900885a31fe405e850508260b440c4c1892009104e0448e0285a3403438182d10906122c2488413089e101c1108f29131e0854271881b17b5113e3af900d0a0a19dc332867305ae014c0278ec90c2639942c983ef0bea15a46b24413806e01841aa8e650ad250fc47c8857082302541ccc2151e510b4603080bd102e1b5438a871905a61c6c1689005201a3f1c0448fdf1c061cc41cc93d3081e313a1ccc037116222dc9e494bd0082375c04a8ec90bda0804a434237817a024c0478e0304261fc4a8f40c58e9e0adc38780ab0472034440c88170916124445e86f1046e3d943fe84371fde106c0624237846e14cc171cabf104a2b0a149d27f1b1d08de11b87fd1fad08de11b8f608473002c06880bd056e389c387874f1032205c37882390ffa38da11cce0f046f122c24887df083610dc062ca95104a2a3a055c819102e13fc260400b81a200bc05e8749064a03140058e0f1c3602ac70f8631010202f422793d682f70564a4140ab817a37b437c853100de104c71b84f50e4a0acc6ee81cb101a253c4a6895327921e4ca1e82e127a6148c1b7840f0822185435387951c5e16ac2d0859b0f0e37f4711951d00f254540b0910d0bca37e4055803d10825314a1f8687075a23940bd80410f81002e06280bd0e920c94068802f0396203414984f70e46018c29c800b006e1be46f68965129e25344a9821527921e4ca1e950f287e148c34385e30a961a9c11b88e5108a188ca888f0e846f08dc11c8de705662102005c5390e463d841cc8fd705c614e40318723129a254c3c9943d297a0b849e9852306de103c30a87951f9e16ac74780792a2a396c78e821500150e66a88944907310a4e062802f05261b3c7df43998e4a0b8ea6a81891f950a4e068802f0df214fc149849705c64f244a7874d033a18cc70a42e3805e034414984970a7e1be417194bd12a6067432e42e3805e034414984970a7e1bd41cc82e31eee010475942e38a7e1be440b806105c60cec20782130c763b0237ac6f90a7e00bc0688293092e05f432e806105c60cec2078201042a3c8431883808cbb3d94319c0891ef5125e29f86f9091612443ef8721086e1d344a7894d27921e4ca888f651eee02040208eb30c62112a149c53f0df200dc40c88170e32125c390874d129e25344a993c90f2652f4a87943f2a2217b42ab87dd059e0b2420087771d663dc41098293012a025c727805d024a520c74144978e3214fc37c88190cee205c24b866d0cca0adc31984ff0de2197438e874d129e254c9e494bd2a1e0e642f684010fb918ce3fc8fee87333dec76a806104260cea16ec2151e39063e41c83ca818b063c16e853901a203141cc86330c323dda319c8bd0e763dec38e86f7173a1efc4a7946b2a3e17b430587d507de3aca1ccc51d117a1d243a38f750ff23ddc37b859b1ed20694a8f8e4f0c1600c4aa38eb2818b0b740c788bd017a1d2419280d1005e0e6439d86330ff222f438e84830922110c06285f106ae0d541e287410eaa238c10086f491c714e43c189668eab00c40198e3e8e834094aa68ed08deb14e42d586f5173a25344a981bd297a39d471d821300151bd63cb90188733063c16e853900c6147445e871d017a1d2419280d10e8e1bd430c902b07322e7237ac53900c6104c37a86f703121e4480c83b70be255ac1ee8ecd0426255a16ec18f017a1d2419280d11c1e0b7430cc6092a3d0b7603788bd017a38cc37b951f0bda182c70083ef05ba38dca0a87bf12c50b7639d82dc831f22f405e8749064a063c70f844f8e7a0b762278e2e831f034405e8749064a22f40c4818f1eca3f8c3cb8fe70e763fbca8f860b0c123b0443b8fea831f22f438d84fd103219dc24b866d0cca0adc32e873d031e40a43cb8004831f22f439e818f1eea547c22186091da221dc812418f8a0a1e5c3d082dd2a3e110c3048ecd10ee4062068c0bd01a23e8c45e86191f4e1cdc39e8325031e3eba30cc0d11f4622f430c874f1f5d18660688fa3117a02f470b8f5d00c21d2429c8619064918f6018813f0125186638e81891f661e5c7db94d507332534152c7932805034605e80d1064a3ebc0c487ab1f65034605e8e1701a23e9c2998f5d092a122c15b830d0e1e3dfc152873307323edc1bb85278efe34d2152cf7f1eba206424a881709161bc437183991f6e0ddc3bf8a7281a3206440b82b709fe03447d7870f098103467ae802f017a02247dd84ff0e920c94068873d031f3edc3cb81891f65034637c872f017a385c27a80610566206440b82b70de21c5438c8fb31f72559c3df894f129a54743c9875505c2518c7db402f817a) (ReplayFast.packedGroup 6 0x15e304860b080e015a020c00b05f600bc031851d1032205c02084fd0e36515480480b31202215c04b80311cca069420940b3805e002c17d8041117a1d0c40c881709fa1c6ca2a900905de0bb4174871d05ea3e3c17b8faf185618542cd81471fe60e6442980571e5248841ee84df08a5010600582f505f600bc17b80630a3a3f1c01b8097109e213442993c9287a488404890090b563a6401b8f8f1f5e205c241848b00823be4106863920221d0c3fc900d09d61c0c2709521298a114c20787d10fea19245ed40419f1e3ebc241848b073213a479484df08a2103c23c90090e5230ac30a804103d2404204bc00b05ea0bec7c782f71f5e034411b409190324a8a017c00b05ea206440b87230a7200bc27e871b28aa024440c94d5012e03143d18ff901664052062c8191f2602cc7c540978f761e847cb4091818a002c01788bd0e860bbc17682e91032205c38d84fd28aa14e403182f512a652f404b8f970b363e2c0d28f131ca6085404840978a721c8c4a6943d185618544a994bd028e14e44a994bd0296166c04b82151e61051e0318225006200cc0f981cb028e025c10081fb031205f40d28ec4828f0494098814703ce391c0d282211d8907ce0f98e710c72390a0f9c1f30c7206948004225812a024c1008213041a049409e81310312079c0f9c1a51de9079e4a481fb023a05f473a41899c7e4ffc72140c5801600bc40c88170e3613f4a2a82f705ea3dfc3d18fb6805f14e4031800b05ee0bd401780c51efe3e8c7dc8189059e0b246f68037129e254c9e494bd14a6024c2ab8125027a04c472b94831d15031601785390e462034062803703e637cc3e7821303cd07ce37c8037031210044b280370a721c8c40682131bc2079e6f6894f129a4f24a1e81e714a630ac34385e30bf6152c353928c83131c6440b87dd0bda37b49e081e6818b00bc7e9871900160bd47c188170f5e3f2c3d18fcf0dc6292a020c8170e8610cc3fa402f8a721c8c00582f705ea00bc7c18b9d12a652f40208097028e3c72020c2dd1f4500be00582f7005e14e4391806305ea00dc0f38a530bde542c4a68953287a52f4615833b0126181c0208f7f028e3c62020c00b05ea08547898215027a378c2a586a70d0e203447089070f5e15ba017c6f70a72519a005c0bd001600bc0628e0f03123d8429f88071eee20047bd82c7129e4f240f385ed0cda122c0208eb300a60fe411581c502fa38c20c4c0c5001600bc1848f5b0f763da43688e18818b031405e800b0612384c3dc802e818b00bc0058309031222c49e4822503e600bc1128dff005e06243c9894d2a560312112c02f018a14e40c48793129a002c1848239044a542c7cd4225801600bc0c488b7297a1e4c4a680c50a7208e40308db30f5e00bc0058309293a1bdc3dd82cd00ae3ff20f9c81707f61c643ee85ed1a1e079e37c853f2a1d0316017800b0612031445e81e708d6015a0f3c1e70f760b7a0f3cf8b1fb61cf43f940c58016201c0c48793129a00bc39283091bfe079c7c18fbf018a38720c4c061005e002c18481890a8214fc29c846b03e63e0c02b8f8a83e74a9494781f300ae3efc0628fce80af015c2f841f39ff23f6c8eb8e9480af015c24a848305490626017800b061206243dc872500c23e0c01b86f903e63e6c3a686f9129e254c9e494bd2a1e010419d85ed1d6e080402983f9038a05f477282091e2507ce37c881707f61c643ee85ed298a4f040ce4189805e002c1888309117a06240f9873d1c1507ce11288bd04620dbc7c3950b1f361fec0f942398e36205c1fd86090fb9089645e872500c24f4c207894d12a652f41688f970e7a1cec7c38f9f298e3b9411282d31d0e167495082391f150b4ea1e8d8f0c2a01e40de944b024a3c4c75b820f012d0b467148953297a018416881a51ca604ec78942d1812600c411cc1a51ca50626030802f251e062411c8e0c859b1c6c40c83fb0592406473685890eed08e601794b904610626030928f117a015c017800b06221ebc0c4873b2b5e40520c4c7af00c24a3c45e82390e7a062211cc6d12029062645e823106de07ca062c819092a122c39e91d7286900be00583111eda02f47138309092a120c23580c51df2062411c8fc700ae17c40178fdf0a6e3fcc152c1a52b5e0da211cce2700c214147018801100e404480684250e5e1efc9e988b5126a1fac3f38615104223c4804418988d611d418880bd1c4e01841848f8f1032205c15b80d103123f1c01b8093109e21349e48793251e402411c8fdf09fe1cf437886f32a1e17b44578d1705a600740e28ec8847324f4400901083133e3c45e85f1005e3f7c49e823920210316005846308d611d418880bd1c4e0c2406282a5031218c42f583810daa005416b4189817a002c184831108c6389c23580c5054a13fc7c78819102e0adc16686f10e7a0622152ce271f8e00dc7b68f8f1fbe380c39882a51d32019c09888b7297a20d2152c03700f2034441a884f109a4f24a1e8d8f0c2a512c7648041100e4032062cf8f117a17c406282398e7606263d3900881a3051c79440c59eda00bc45e80571f1e12542418747018a0da4ad787bd1fe503160178fdf117a1c7402b84fd056e06940308f8f1fe6052c29b859d1d3201e405a802d02fa3b240198093054a2132017c8bd1f1e1cf4804802f1cca0d7c71a402f917a)) (q (ReplayFast.packedGroup 6 0xbbe3258645012200ac01081f705de27745508a9d1462073c28184130bca1f9c504450381220bbc4ee8645154228c40e7802b004207dc32586e90db6006427e86970a9e256c52780e515320eb43bb91f30ed22a9a177c2ef0c9602442f28697005600644ad80e50a02191438c450194820a2c4f942ef85c6191432588f308a21b0437486db0a0213f4471850305dd114637486db00420104362816502d21764007886113621dcc2288f2c91e71a54471c3550e3320a438c45038b1a039c3b8405789fe13f402b444f8a061b8c22748df8cca19b4362437981fa0de246cc61d24551d562668754917b1154a0747f1a44e49bc1bf911e86f30de46614787895637423aac455299d13a61de84e88b3f132c26e458b80420064054444f889e497c2d5911a8a071b8c227859b0b3a447224bc34b06864baa048c09106ad03d624a87f081231b8c04886c30d2a1ba436d8021004e194423c847110b213c43b783c3077a114408e861101ea49743d2926888f31b0c34b8695117a2842227c6e309fe494488c859f24ad03d607a89cb0506264a07ac281052a267a02bc0571fb6387c29e8fbe812300ac01086510c8a03d43608091047a37a44d881fb09064392048c0f50d8219442278645012200ac01081f705c6010423c89b11d4e27e441289f288f313fc27e848b090600bc40484ec808313fc27e80410eaa26c207ac651089e1ba436d8021004e1b1433786b305c611e4404885909e2046c1e1858b077a1dc422880f511b111e62e1878688a7039c2c640918122104e01580190ca2192c0e040918dd21b6c04884790edd024625a84c9012221640138021023a184420989c114e6114c3c1850288270084013811d0c221dfc28184970825140e37185010a064fe436087b122a1125e0838103133d024642c823b0042009c46f8091023a03d63bf86e3202a26c4360849681232164216823b0dc6006401384cf1e92486407a82ef10121b044d880912029237e25a88590992236653989c10dc60084013811d0f06040c8ad44978dc613fc3bf8496919f202427848cd8c960712465c4d504f522f627f84fd0c8a192c5068a19142a141c28f85b9264d21dea9893a28e332b3c5718adb13f2291c579880f0e312186010800f1362120c24a800b06c5210656785b9158520e66ac84ff14222b1c55886330a3e45d241ac4e1247d1fee27184e5259918ee4cc82970ff50eb61d68a9689cf139c5ec4563a6224bfc29893068ac3158c2b090dc88a3114452d8767159517962f2863b13f920364d6829513b91fee32889928fe7491c58c925c8fe3002c1b2475589fe13f43aa402f805e380a1e6c4ab079909be443826e89d312d427447438d0a1d0a3f5c4632a111f9e0cb915e8fab20bc4198aa68f9f2a8428f8a968f0f13fc27e8787266214c43e0c539213d1e5627f84fd24a2491c299906e83eb04040fa478789fe13f499382df26910d5627f84fd15be2afc28f835524891d5e28f85ac8eab578c703474385321d0a3a3c685053a25623a1c6bf123220ea0dcc1b90d7d1d06263897889d729ac275473b85ca118c18f472f849a485c2fd47298fa245fa390c5bd26f518e625886388e331ab411a85e3119e2f6237ac3c920351a6e4018807212d101e258840684af1a6c12b46778a6641c2203c3d108aa101a32ec3d108aa133421a463b8bca28c414b89ca8c7313445e64633958a065c4f4458b8dd21b6c28084fd0b1616341ad87708c4727bc14b8a188c27270414d8a228bcb17944ee8281141117961458285138d1686080911c8b13287c14d8aa689831ecc86b4497a6d24d6c2ce915a88f34e1c3b8447593822ab4280850301420a3c33d86b3148d114e52380ff14e511463b1876514ad113e0108019089b2164054441789a255921cfc41911b10aa61a1839f0551104e4d481011451104627084e32455100620084e309ca4b22200d23709c248a21fdd2cb09ca48e21fcc34501810ed61a28dfa875b2a642838a9c873f23341da4399919655121abc357071b2ba44128aec86af20ac4178af286ab2b542838aca8677160c1ad80f485ef166c93742ef8d2a55a2176c23b14190ba61a18dfa85bf14fc66e42dd89ae09ea16bc3c505920d9a169c889124217e2168c56524950b3644783ac824f049c04742c780ba04cc2a08092846f017c11b42a58f2650f447993d284c70f74226423980c600d44a84237806a083404a4225970e2dc2068c6ff01a107ce2ce911e83d31c046fb41e78e6214dc0a58860834b1d5c46f876e83270ddc1184189827a0184a4641479032576a068c03d04c503163d78eb6817b103c30a81928167152c3438416812f018c0198213012902463cf9004810734d44128d3280af015c29b85331f85015e711852f1c3501067908e090a663c72017c38d1c3e14c470d400b8016534402b802f00160bec05e8e1f1fbe150429f8fdb00823efa02bc00b05f600bc02b8fdf05ea3e1c0488e1080af0adc00580570e2a1d1417a82fb01063e3c7c988190f2e1e2c7cb4083856e002c02b87150e8a206404b800b05f61d1404194190cda122c6f58f28812f1ebc3d1878b2029015e40c881709fe25fa017c0bd005e002c17d8e2705ea384c40c87a3254638ba020c00b05ee0bd4241849100ae547a017c51d00160bdc17a82fb017a120c248802f008214dc701951f1fe6) (q (ReplayFast.packedGroup 6 0x19e6537882514e1169e4a886eb0dca51ca1bcc03b285a50ea1bbc379198644741bb9112894f0e94081874685b7129c16d44a38a2e1aea226c5fd0f950aee15d82bd1e5e3cc424c440b8816201c201442790021fe4204435191c643740dfc89f21aa0d1486b409f83961882014c6a50522298a00fc65112a2192c00f802913aa27c44f587d10d1211c4251885907460ef41e1899113a6273419488ed0cf2210c1a8401f802e007c2264029802e19444a8801f089a194404f864b002e00a40e28645037e20243fe889722c200ac10582a7842241020dfc95108e2234204fc95110b2027c4a886510dba005c00f80290dde0a9c25a81bf0c961f7405489572a9625a4213808d0e5226e2213c017004a03c401481bf13aa26444e184270b4e27aa153c651002e00a432582a7038a49b204fc9510ca2005c01484b3013e1a5c4669380813f2544259809f054f00a43288017037e254487286dd003e1bbc32586450fba255c0fd954b015237a44b482a7011a2462153c651135626444ac899a813f254425986eb0dba0aec15b83c7054e027c1b14729935626544d981950e51225e15c801f00520af40fb889703f525e63bf917c92e3120c9c04969856e41ac82194a520ee17d453e4957802e00a40e286dd0dde1f744ef8abb14ee2acc0cc872892a32544418895692cb25941418a3d0eca28924b2ca1b0eca27fa4b1c825137925664dc89b5132a1a4468584cb13790f3e3f183ce92af20b45774951954620945544945928a25448d0853d2331254629985372335251682490470a5e412a49ac2350d5a24d249ec687126b152ca69491993ea20944f848f38ffa10da476c76513e1238e44f921b068648c244fc34b068e4852448c7fd117510d623d843490c312d49d94843817e109c9e389e4884f270c06389cc879f0f3c21348418b7a4752052c0a505960c7241ccdef167a1d8c5a0480d901a416c8f4821322cd2036406904b041a464a406c207040a4252079c01b002203ca3ffc80f0d1221d23f4c6b30c451f9e26b912a8fab1a9c2e2851f0b691f3e26783bd27111e2625a869708461e249c0458ba722331c2c544e988e213a23cacbe3002a3d3a3c4cde90dd2184238cd3a50e3213723bbc51f0c411dce359827c80331acc895801904f509b64bd826c8e5f1a2c0cd872e8e33248444a46f1836226da1b4c3eb06d1034e1a380d28dd302d402680188dc74e4423d825a8db70174421463d80fa4fa231dd261223e04cc83c4633974643722f8c58f0be20002311c6950bb21b12309c6a513421afa1acc759016e14921a4c5370691006600c835883e300640f845e5803223b22ccc019146d0cde00c83368b1700642cc45898032227a0d6c0190359036600c80d886db00641b64527803232f2198c0190661140e00c945489d70064378402d803200b2222c53d14c90fa639280610df600d41f493d309d6025422291d3033913ae37d94ec87d31c9437d83e886b712c4275417b86b605ea280c06122520bba1c0c17d044218c41c08081291e13540da847909ff1164a0744fda87e53fca6244798c16088473f447580ee193c60786d528851146305940c889f4e645e98b61052a30f2209c04b0a290eb60be821d008e07721cec39d0eca1d8c66a439d9ace1d9c66d438d90321c243b742e380160b8c79f8e5306963e4a1b4c207177a2e6c0ec8bc286af1ffc3f4863c85df01846cc425d8152011c12e42ed8a6e08e2171c00b05da0b8c7aa42ed868a0d0c73442e3868e392a08dc7830efe350a06ec7830a4d02860b28c388123011c039821d0151015e23d9380808300641b48365016a2242017c01901ba261a015c02b238241a4102917080574584822820320a9009e00a94b4803300641ab40219242242a00cc651012200643ea838c8033015c04884ff0056006427e80210142009c36186c10b1626c424884830016192c171802f1006202420281c527020104309863b10521622020c0570122008405080270d861b044d88483003200ac32584ff0b1613f4171802f100612440058809080a07149c0880d1411009e01080570122009c02089dd135a0a2451840418122008401385e50d2e237c02b847510521402013c02111be015c04880a10032009c35989b10d261a5434b864508f2104c07982e3101a0bbc228402180ae008400c811b0cca19b4054804105c5046e02b80210032046c17686930d2a1b0c34b864505c602a441c85b90f29046e02b8021004e1b04359811b089d0bb602b89b10476162c325804108262ad41768a2713c50d5619783bb0739015e1ab82e30c8a192c1d685030826015c34a86c308f21144319882913e60a5c1aa445188a213fc14b862313d216e48d0445186aa11448bb42ef85de18cc311882906a9188e28f86228c6727e40cb8ada85df18cc27f82ef06aa4944228c82910810bbe27f82450b7243ca02bc50308260eb417186e305de1acc456823d0c8a13fc22889b10c46122c895851f1d823f9c02b8e5f048a288c3c48a048a070bbc359823d05c6192c01580190d2e256c4d8848b2256015e0ad815700ad0eb617786b3047a192c04886e90db600ac00c84fd13ba2a9c28186970a9e256c4d88a4f01ca2a641d687770ed23f2a281c64b01222a74359823d0c8a13fc2098a09032e140c1d6869513621f3c7604503812213fc27e87cf2331) (ReplayFast.packedGroup 6 0x41e4019889d244e016490e93ef0102473c0bf8311248500e602d9235000e447c8c0805d24c2536c870803900ce489c03782f302964872037c067244e536c87080ad0256155c2bf800501a6219c45582fb05864872033d4db21c21cc402c921d0da20bcc0028557068e22ca02ec00703e5016e003911f2302016c930805d20f2235c037405da302001c02d9261223e04cc019805d062e0c04921922700ce023c08291cf284a01be2ce925880b7536c40490e1248600e418c907900ce0c34180921d07d6489c88f805d29b64384093884f109a4fcc3c982c1058a0b0c19c86c7000a0b84ac487f0800f4604003807900e201f403d91cf20f24964913813f243a016c032c30d2469016e02d94e924e202f401983ef03ce01949304007a302001c90e82fb244e4fbc92c806f2a3e1824938830d246a0c4c1889079248600cc03383ef00ca4984aab834880cb019ca6d90e1027a5562003d18100ca489c1809235000e4984a6d94c321c249640a5c343007e0c1c83c813d00c60c1492180670a1d001e8c08065244e0c0491a803f0e1a0564183907902960c14921806707d60624304850d2a96155c02890e106860b0445388ab10c652f40034189a302490c1f59079057e49c4204886515fa018c117942524b1056618081250b6e48d4183907902ea0ad444e800524b21c041a282ec80cb016491a806524b250448eb861524de1cac18b924312be18c48e7406580b248d43868f351e720194930816129b643840ac80050586228c3c981db06de177c08e86c1002625a20acc16127f9019602c9235063241e40328537024a0564177859b21c2213c93793f3071e35741618004827f016491a831920f200d4386801100f2473ca9494e92a96460493885ed040a05e40d0406580b248d40329267063241e418b9243027e14dc92c941123ae54a4318861524de46044ba91ce827f01949338059246a0c6483c83172486019c01a8061012a213c9f994c924e204fca7e9180827f01949338059246a0c5c921831920f200d40308067012a214c910884f27e60fac40282c506721b1c4b3836f031d019e10995292301019602c923500ca438405a81590fee2642032c0fd00b23ccc79b806520f2150409f87a10a01019602c923500e205740258059246a0c5492194cd1e9e555493891cf0e72460202cc05924b2019483c807711ba49bc9f787a324cd01960328189249e016492c87af00ce1e8c002836f044e49ba0c4c06100b249640c4926705aa4a3c952926f23ae447a16ac03511624fccaa281e921c20ad4002418980b249640c48231a986447a0c4c05924b21cdc01a85eb239e05fc05ec80924850196032926680cf018429f82310f26136a032c08707460afc16c82d480b30afc032805910120e8c16c831c80b30164032873100de062492780430a5e498405e831b2486019c45882afa7e60a4ea6483ac80cf0b8403393f506de447c8e78071065a3d3a0c4c189017a1ef4930418980ca1c34025954b0bda3d3c18d94cd2a52473c9219271230200fc0bc820703410166032873100de0e8c15f818920f21ef493080bd00b2493c0c894db000a0d9c87081bf05862cec451879307560b8202cc065031241e43de9261017a147402c829283130194398806f006a0e4493082af21c2069c09e81890e0223a41b780051aba49ba1c8c03500ca1cc4037859b029649bc1778733109e21349f9879303d20b84002836f2a190abe01a806529b6493c38382af114623bc0f4943b0dda001419c85570ee90abe398806f0f264a3c17094b924dd019603792670df601941c890790f76069c15792608723499c03287a31e663cdc3de926107f2551445188ab0f5e1e4ca1e88f7000a4a946c781910d4e493c81381d30ace157442085e307210196933873107460afc16c85390a6a14c483c9261249e02f41fc804b00ca551403888a3223e1e4c03343f9a4ce0e8c15f82d921c20abc29c853120f2493c05e80450b0201940798b352a9e1a6425d860b27010abe87086fb0e6201bc7998f3707f241e401a84db0f262924118911f06de056c05a811d00f2473c15282af0129136e01a86fb109a228c04983b128750fe637d84db0f262ea4952911e817b1cc40b2815f21c2447c1a1803b00ce22cc6fd88b10aae493c9f98597121e499a02cc0bd230201641d6c80324e102f6398806f075a22c447e93d3017a363a149d2590636473c38382d91e663cdc921843b126e1064458829316b64f249f986170c36074c37683f9284e16fc49e48e985de514447449938f2e49ba4c8c7ad0009261e8c083ad129d25fe1ab88c721c21ba48c045fb8d16066c2fd497b80224fa24b4c5132a9615f42b985fd0cf5256633d95170d82194a4abc015002207ea48cc4b31e9523b611f80d91999125e24b90e8818701ac06144a78b92129a274c4cf09d10b7e29d82de855b0e9c15643418d4a0d02474c061251d22f614b8dde8af7133445e42718d5e09c219bc487066d0d662bd835881eb120c07a43338ed60cca471c00b1d6123460058edc913f002c79f4843998e280a3a3c949167d16be35385ae8a4312b4290434185220d020d3c03b034d05160dd81448e5313344744337892a0cda1ecc3d90aa91aee9c6801e8b4f25442d384d1099e19e43948a3d10b2305435d89b88e5320945218859182a26f435dc0ff2239)))) (q (q (ReplayFast.packedGroup 6 0x1c9278037007223bc47c943d10ae02540498201041a049403291cf284a49646c78615037900e601c925900ba50948e7405d8072496401d921d006a489c003924f006e0c34a618059a46a05fc88f40398076487401a922700c2001c92780371e6a3ce449b81db11b6473c1b7840f00b2240442b8039012a024c8c08201024a014c0be832b24e21c0ca8785ed038a0fd41ff805d00cb00ec90e911f0262019202ec07900ce046202cc035244e076c1b789371b1e01640028d5d0f0649ba02cc6a7000e493c01b8f331e6e1bfc6eb943f0bc602ca01dc035244e0184003924f006e3ccc79b87070076231c8c0805d109e21349e493f30f2650f437681d301820b14a64868706720f7c1f3806f24c20164a61925903b6236c6c78329082a178c353854b0f090166938870b0672001c92786ed0aae074ca1e8793006a489c02c92350e0e0acc27a8f331e6e447c04b8099000a034419f876121c2059c59a93ef24b21cc40ed8d8f128e0df42f188e70ea5025e913926f0fe25302037c007249e1bb42ab8035244e016491a8061006e0d5c22290e1000a0134aad817b24de525c88f405d806a489c0308007249e00ec4639181088200dc0438237012a024c8e78201024a05f4a12925900ba498431d897f002e225c0ee861511fa363a02ec007249e0a4c45588f724ea1bb201dc035244e001c92780370a664964a1291cf1006083420c821f24e100d6003924f060e0bec180830520f2487491a9243006e00d42999259284a530c8e7911f041a03ec157884e806b00ec8c08007249e0bec90e8707060e41e401b830524860c0491a82b900ba496403181a721c200d442793c927e61bb40f480c100de155c002833924c2556c17b4035800e493c01b86db046e00d2037c007249e0bec90e8707060248d4183907900ba496403181a721c200dc0f480c1000a0ce42c1877480bb001c927830720f200dc180923505f6487402e884f27924fcc37681e90182155c00283392ab61e9c937405d800e493c1839079006e0c0491a86db046100ee003924f060e41e401b830524860c0491a82fb243a084c28488ab297a03ec88f80392986496201cc533012d00ce18c8313246a016490e4007800e00cca949266806b473c374911e8067001c02a94fd24e21bdc01c803b006641e402e921d006a53249f9894f00de46ec002879724de030ca4e80b8818714e405cc7c324b101be305800680bb110c00340338076001c02a860b05fe46ec01992348077001ca7e927100721bdc913860b2a3e487401d80c307d2473c83c821d00b900ee003860b2a3e4874913803929fa49c401d90790a7200d492c94c90702228c8e78793191900ee91380070c1600e4114805d239e323445893f30075017602a954b0dba05f4039805d005900ee0038229244e182ca8f921d00b248d402a91bb000a1d7401c94fd24e20b0c01d90e101521604082403b8616058c90e90e10076532201cc0070072110c90e4039a486001c02a8039244e0bf491a860b237600ca02ec0550eba14aca114039a486016491a831520f201843928039000e015479a8f390456182c3ae91bb000a01bc02e85810ae615f40c0817d21c225648e782c307fa496415288a28073001c79a8f390072489c02c9235062a41e429c854124b24984115860b00ba1d740c085730afa256201cc30320f214e401c405d80aa182c228875d03820fdc2c0857d04b5001e084925901a6473c09e80b92486017491a800724ce460409f92712a921ce40959078827f042492c80b92486001c9339181299a182483c951f0a72025c252921c81a7034c09ec00724ce1bec37b921d0c3249c2069c10924b202e4921800724ce460409e921d285222aca5e80d324e2533483c8539012d034e05c9243000e499c8c0813d243a50a49f9894f02124964069805d246a55245ce90790a6a012c7a7816924c104f608492590172490c02e9235000e499c8c09549061641e2084c0b92486017491a800724ce4604084921d05ea547c913860924e21ce4093c6cf239d042605c924300ba48d400392672302042483c804b299a49c409391cf0e7204ae17f9226824f3d3c2f581690e7a4984090c7a124dd042606980b92486001c93394d1244e04841f440d38172490c02e9235000e499c8c087230e4a1c7c92c922724de0bd40da860305fe0e2c90e91cf0c2a41e4217942900be08140bc840f021102e602e9235000e499c069805d246a02e48c08127243a04ac09e907900c204fc009801100a243844039271031a228c4558793297a0b8417792a106de049408e911e827f049c90e800724ce04ac37d9181027e49c49fb818c827f1c5c304954a827b017418a92348257049c90e805d246a048418a90788243001c93382d900ba48d403085390a82496493081210026004402888af21c204ac451879305c20dbc9e887f0825746040c682c324e205bc002412180ba48d479a8f392b5e0014095833906964384a7d858102ce1b54aa78b3502421814a8b93d6825756bc002800724ce460401f8f351e72243c451879305c20dbc4c9873d0f1e52bc36b862b12d1049e02e83092469041603b92610a6a4962069c72501730bf4913408fa9a2489a037c7ad24c1019e08e827301710176003805b8f72499a01cd4d124b100ce3d78004800f4604003911f00b648d401c925911ae) (q (ReplayFast.packedGroup 6 0x28b20d3c9fb138a08d40d341f39022049c09e823303e606240bf84cd08be43943ef81cb091907ce40884f509f613e411988e5031224843f185f9032e27620f8c127027a27144ec819b0eaa275a0f4c80f0fbe06220cec1cb01fa0992093c19d024e19444ed4127833a191454f8127140e08cc09e868b032e13d427d85f9123a13e4552880f0d4e23820f3c4fb09f2204435488e0824f04f40ce84f509f6079c09389290d9217e43448aa4824f19140ce8a9f15561aa427d84f7024e188451781cb03a21acc0f441e78d2e04f40ce818b033221f453a413d8c9604f20d3c1cf02fd062627d84f7034d04f656c813d033a079a09ec13d031202cc0f9418983de04f40c484fb09ee07c451c89fb037612d40d98a2b21ca272451681d1098a0f3c46a862083e319440f8421d8efe16b20f8c13d03e207ce3258a1283e307bc09e81f10996062425a90e50c96049c54488450fc633c20f8c64b13d907be322882515b9062632286a90d5e285c0598a3a827b19440f78233102219143258ad113da1aa409e8a391bd2072c0c4817e827b1aa4265813d03b507be0ce864b153507a64658a7e83cf209455241dd8996076e14084dc83a72044354817e80431a1c2b680210bf1071e3d59254837b1544032417f89f613dc0bf41b7a44618820dac0512729068648281a0835b52bc9f486d50022144a0d3c1172aa5068627a84f7011a150a0cec82d10622bc20c9c97b0a29063e345819705a622f20c4c6910d162b4a0bfc117125218820bdc2d30b2905e636485f882df29140598a2082b31acc34b86c48297249c48e413f908e16b2098c6ab046a13ec27c87ff026104f644a8845024d04c64948126825713d427d84f90d1a2384483856a824f13ec27b81cf0c410486172846309a607bc1c383a0812b025413f41198192298c07f83ab110d045e27c84fb10e9045626994f8821301f4a084105988e03ee4128c48808706dc24b4025804a010a06cc3b708550266359809904f5034e2bf84a081a3032c19483a510921482061c0c301a22e3c0cd8bde81a306540cc8c4c8187309c5e081971ab500de1f88b550589005e00b80368183005c47640bd802e1ba200cc017003102e600b858a8167005c3c44041802e0102017c017005d02ae00b80aa8133005c0f84097802e179204ac0170b31024e00b8588811f005c5a3406f802e06b2036c01701b101ae00b836c80cf005c2934065802e13aa016c0170059018e0359504802f005ca3c895080c312e41b84059865225ba00bc01707922542021c56121b100ee0568378804b1fcc2b082d0803f1fe4202401792a2010c00b8ae510562bba00bc04300761bac36e801707861dc4012801f09a228f4144828313e21aec50d4025847a016200fc043077a005c01d8aef14de1bac37286dd0dde1e043c6801f038e28f407f82831d3e218450d401f8c72007a00bc043002e12d41de8aef0dd61b94537878d0f02169c15d4017808600ec37586e50dba005c0128a1b077a0f0c3b88a5901e2031c3c7863280bb1f2c33d40438086254202dc82f0361010e02184b1105e007c378405984762594034404380761bac37286dd0dde0af415b8825105e06c402184ed097a133426884cf1522290c33c81c7046a03fc00f84050f9a1f6c56b86890786203c37586dd05721dc452e84ad0eca0ca440f913f2266260c4bb404388d2007a01dc963137100de08b8115005a07c41c24033864a012418f40078066499c003924f006e14fc83c853124b22374937803b243a0c2c02c403b80b6490c01b8007249e00cc933853b24c214c492c80430a7e41e403b803b246a53440b492272aaa4604a1488a30f264fd4093405b8066499c003924f006e14fc83c853124b22374937831500b31e8c91a403b8066016a01cc7ab000900de02c803924b2001c927803b20f200dc019926712a652f4030805d24c1018603090e10066499c003924f007641e401b894f2792294c2ab8063246a059c2ee406392a652f44a6879300724964003924f007641e401b803324ce1b6c88f91d7081a49bc3a28193244d01860199267000e493c01d9079006e253c9e48a530aae254ca5e803924b225ac9509261223e10343a2922700c237340494039800e493c01d9079006e00cc93380631bda253c4a993c9297a294c0498557024a181c01c405d858e447c8eb812080b3001c927803324ce1be4a4e874d24b2010e01992670e4a023a01dc05d246a00cc933805924b21c8c01d9227000e493c17c8303243a490c0218ded2242261a021c2f9243a473c036803324ce1c8c003924f0f5e010c37c8f331e6e37b44a7894d27924fcca1e86ed03a6551406085230aae152c2f190e106721a9ca5d81f309f9017601d812a80b3023c01dc03324ce00ec90e830b0f7248d201dc03324ce01644a7803a80b3001c92780430066499c9e493f314a6243c2ab833900b21dd400240598066499c003924f00864fcc48793c90ece294a01dc007249e1be40ce40398bba498201ac2230f2900ce01c9079006a00cc9134039817a00d49138061000e493c01b8f331e6e00ec90e8059007222c445b93c9297a23fc04a8201042608348c091cf02fa5094195925924e2363c38186a7287e543c2a586870bde21da02cc03b243a001c9278037006a489c2999259284a530c1868059239d00e601a922700c2) (ReplayFast.packedGroup 6 0xe9c53d43b382ce49721d6c43908fa13b211cc6fb0a7208e21d0c3c90a150e463b1876717610e2e3b1876718f109fe2e8827e870f03f452f43858efe1e0c5dd43818efe321219fc4ef02c2105a182c305067d06e614881b886930ecc1a442ed8f6a0bb202cc3a700b1026626a809886f313141bc437d85be13ca06cc32f01b10d361dc834c86f307441e7436d8d421afa1adc1971aa50d5e4178ca086a71d8c686434987560ec46624345863e0c9402480a8867f2d340838b3085730ae4405433186620d8a196c3ed1ae50cae33094dc86130b7c9a3847105bd0c16080810319090bf635b912485ef0834821407b80f601c419242f58daa39ea177d48105da4d843d1936885db1e743d7936283731a940dc802885c320bc6c942df906620ac4178db485b335ec6bc85071aed0b563418685188d0b4616882d50a6219da16ad2530a7e41b2168d245249214e483542c789b22c6c582819516ad0b0e25d938085831d6c15fc0bb0a490af63b6876b00c90aee99882df0f824c9a04ac4d701290ae636a87dc81d30cbc1db80e8856f118c18e42b38bce1552074c4bb01d10abe0548f4f00e209e2152c82b052720bc660427f8b762dea139c82b105e2e12127c82b105e2fea11bc82b161508c600e8011038908be080826e844f040435689390efe23120c4c7c7030a145a08ec11d0ca2062210fc6d91275074e346876302a3174c0a841a18fda55820a9c7630eca33e208ec131034204741d983b1075636b46828f491a8104760d08227026206240d08bf303a604740a98cb91bb2132c3578dc1011a175c4d3415397e6074c059861118ca03f42e58f491a0a370421f81530cae195443689130b661dfc6ec41d38542074c6d6411d8342087c0d08dad0262047465c8d4101fe131c5f986ad0b9614440468dc0823b06240d08bf301660472113cdad043f20b46ec41f185920d6a0e9c295051231940598cb8834320c40d041a783f61d1c0be8f4c8043008424e41a1834220945fa41a1834e074c0d041e991f607da0e9c18903d207c410f8131045e074c14a81010b963d24113422f8d2a0a54359861101fa3d2436285b7044f1a44412843f1a0d087e0f8821f0311054e0468152843f04c414a811d023e1e4408d81d30202087c22f9141044e224c4398cfb040e084c887903f004e3d3a113cb110ef2350a10fc1f9221e07344128d8c823b04c43088de90c7201e4325811d0f22046c0e1801322fa02a4061808d20e907a60f8821f03d204c210fc8251b95009601287f2843b06540cb8d6883e71a243e883e483e3209463341efa706093a0f4c2950d2233f406487631101069e0d381a1031210b405f84b5026207a426781d309de0e8c8728289104a26bc6c641e98262074c144811f0f22046c2d041e787861ca20edc8871621074e4128cba82a303fc0a8886d10de4e3c484901f14c5069e0c480b3034320946d7419d8d22204a0c4c17f036204c20bfc82b105e37620b7c69708464e04026813d89aa026405a912a821f1ab4087413196fe20945be410f8f06041c3bc93e11081027e1dc846906990086010882b013d0086010810f15d5049e085939081b7036c075802c821f2094573409f95e2008404f410b821e042c01641178ed215c2037c06f125502e625a84d10171027e4178aea8043191404f8ae1022e027c0f98127027a13dc27c8ac1144205bc34b842d07c212d405f818b00422b341b889bf020221a41328a93039e0d4c4fb402189ea13ec27c80208257200490c4117822e027c3228ae0822f027c08b86ab025604c40e789f68263049c04f81170d5604ac0ec8a93099a072c09e868b046611741a9847d15e207a421c412b827a1a2c119817f101e2bc208bc09f148a07cc093813d09ee13e4308819d1bd1027e093813d09ea13ec40881ef0d52027c119868b03ce247408b81d3031217e42fb81cb0fc6062c0cd87cd1bd228b42038a2a822f07bc3548811027a027c3458233022e224c0f38885024e097c26581db0256212c4f088b9049a2a14a058a788257027c26581ef0d52204409e868b0466045c44981db03ce2474481824303e6049c27a84fb09ee150c0e981890bf2021c0e581d90fbe062c0f88473045d027e0f786a9102208740958131013e097c32881a6813f282c09384f913f6027c30887e9125a03f44cb88470b5d04c60958695043a07bc35481f3024e04f427a84fb01660f849f6818b026228cc4ce821f0bf227240d089228263049c095869507c2062c10e81ef027a13d427d823503ce24742fc412b843a07bc35481f3024e04f4113812b141e1a5c059821f146a04c44f3412b843a07bc3548127027a13d427d812b046a08c4483890b124e248404f869726fa0f8204fc12709f613dc4fd809f1bd108c60f984f509f215aa095c1ef0d5220440f9812a844f049c27a84f91592287421680b3017e28fc2b6823503ce241a10ec1ef0d5207cc27b84f9044e24b4423821c844f04f434481ef0d52049c27d84f70c3e1f8c50e9413151907ce09e81f30d121a2c3438127143a2af4564842d01ca17144dd41f38b6e19142e18ab71582089c3228ab70d521a5c505865103e5087e093813d09ea13ec27b83e1096a062c1a9821e844f204436286b30d3a049c09e84f509f613dc32881f3034e0f8425a818b21ca087e2fc891d124e079c30f82350fc6))) (q (ReplayFast.packedGroup 6 0xfe63458d5e81271b6404943e98d120fe21c3c4bf070d02e61ee80b882bb08040ae4037807e00da1e3c7651b9d0e063c18380870f132c2638d2c821b0e9c08643578cfa22820d0c1a11265054e0a98d0486a70d4c67f426784ce168c3104337a60e187498c4309861a0bec156405b87ba016c3e782de85ef4dfc3c542d5a88e2052167c80308110ab61cd83970e660cda123c20705ed06ee3bf8daa82ff0b3c5d5405b80b6093a0a6c6d90daa1fd2081c103048d016e0a684b121ca016c0a6829301720574152817f27da0fd40e784c70d0a10620bfc61503f20a9413980ff039e1e4408f8783221d053605c829300b60e1c0bf84c7106605fc0e7814d05aa10620a6c17f0376053420c417f90660d5a05cc0b902fd08de9f6811c817302e42ab84e6817313cc05c8237050e0a361f4912707e908de05c84f305be0a4c11b882b08ce13c41e3882f055a343211bc3e906121a94893827314c60d3444988732ac20fd205cc4f301720a3412740b985be13cc05c823684ab20bc4158dd481730a4c05c93ed0d4a1de49c782fd1282170435f86830d0a095211bc29309ea0a34148823689eb0c2413982ad069913ce02d82a489d705c4595817489cf192405c44db8baa1afa252c61d000d016e252885900b512962528833105e355226cc82b105e35d2262c0c9018e335202dc4a50d6e09cc415805b1ae912f619280331e9d12a619e912c894b18e416f4155811a17540aa436d8b920db224bc4bf092d12762638c00892f0a2c273448d87920df221ac47d0be5101e84c923f041e4652040c08103ed0f9600980110d950eee0098afa875f05f4a2b41df875e1bf40ef43af8d52101a166c47d086907960f28215041641820f2d09b041247aa086c1070f0624fca0d949a814b0eec17281e501b2118405240f781ee139441a40f7a462138c96740a582220434052802c816703dc441844508ba02ca13bc825161102ce32280b28207040c0808b98816702cc5f4882517d602ce32583af07ca209431c80b3023a1aa44088b0917de2e4c5e385e304660324166827687cb0ebc1f2847f904a12321f2c3af104a12d4872811d16122e945e7877f020226221d7c3af016618e45fd868d0ec62c2c5f88b9507ca2f221d7c11d075e11fa1f2c0c90fa20f9422ac98104ed0ebe21683af017e2c2c5fd8bf10ba6203c346876308a912365848ba505062e4a23fcb0b172a0a0c5d3445d90b2111222ac5e3126910863539522879b20c45ee43c18d4e152c2dc875687672f3c3f18bf2875f02cc5d3409389a60b94231809314cd0e461d788b8866b1f4439742db88fe0cd44d2425984d244b20f1c4b910fa06ac017825a83b71a3c3b3845c82a305443d38c5c82a348cc3dc926482332e345ea819b177d03de44184450232078c22281510eea04643b1882504b203dc25a80b3174e19148728bf503f211545e840f781ee43740ed80cb01922e2212cc22717662eec1e683a7172a2f9c918842d0b9a0eca113c3c128f1076e57a80cd15f105460a881e30231054608c868d03b61d8c4128227085a02cc05f8f4902a22e9a113c2271e922e9c5dd8b0b172a18441d585d3019203f40f742278ec61a347a48151161603245ca415197762c2c1d5815083b704640ed81e3904a2faa0edc85f123204644128bbb021e2e9a08ccbfb17d2216458481190eea2ec41c880cb03b6089c5d241db8166108208cc85916122fec5f48f49177204645d280b30c2218e45c980fd178e03240f1825905b504661d585d30d5e03fc08c81db172602fc216445d8e6a0334445890d0e4111560ec91ca888b11145ee883117f51116412882d17b5110e62b8765182500de3828036887307440e78c8e885f10ac614819918a910ae0ca81971ac910662e3861282bb0fa416f815d1a3610621fac82b07e910660ae80b902fe1a7c2dd882b105e0fd43a186391ae9105e42c811c84ff12d47a5415d8d6e0df40ae85d110b209ca0aec6b706fa057425a82a5017205fc0e7828d0d02184c26384cb099209fa20ac4b121c9057605c817f0d460a940e7828d0d6e0df434085bb0d7e184c4a184cb10e60fd439a882b105e05721bfc37f239910360e881cf1915101e0e887e327450ffe0cc8d8887fb024c40543f98fa2157a0aec681198231b40e785bb02b90ebe44c898d03bd057614686130e86131c26584c302ba364a1a4c349075d0fde22b934487db07440e78b26843b0874616819918b503a6074801701b105766ba8d4902ba34321f4c82b07d10e1e419947681731adc1be8ce701710b8641582e0869b1adc41583ec867f0b94191429983164d1212ac82b18d9057622a834c817320ac1f482930172093a068c783107902e616f8299096a0344151838709a21ad4663827b082e02e40f686bd04e612a44e7833f0c7200bc0ae8255281a18c440482bb05f90e1e068828d05490a6606882df05320e1c20b80fd10562e5414e8b0b0d421e0c420891510e618e4320885f17922fc44978bb2870f0a64415838685330a8c14c8859105e2c7a1fac82f18d90e1e5ca8287174d03460688293905609fe4178d4881a320ac1f483e7061220ac16f86b704fe09cc1c382930d6a0fb41e680d11a3631b21f6c05b1a190e1e1a0882f1a1903461c380d087d320bc6e743e790b20b7a1efc0a3064106e62e481b8879f1d540e143b98652) (q (ReplayFast.packedGroup 6 0xfd63228d26878f30644128c1684ab095468141b9877a0f240dc81f387ea07cc1e483bd19061acc2688a5503e60fd41de8c8307920f0c68d8c21078e2d2c6a487910efe437c328829517710fd60f983c907860ef41d18b4b07ea0a240d88bb887eb35242658b4b07ea10b405f865a87eb35242658b4b078e196a0f9c3bd078607cc4128cd083e720943b283c9077a1064268898f1a362d346118d130c960fd40f98d3e8833192c1d183bd0792209420c8d3f169a32141828c230d12172c141843e883312d421690e5017e2d346428d1f135e0a240d88bba81631b5405844078eca1d8c66443f5818e308a1e3cb4b1842031c66742a780560f1c1539050878f084c8b0915e85ef4f7c17b435386a61d9c1e3438b871631d43b28cb0849f3a9c7558e07040a3b5a079c24f01e50f9e8c69231041e42321ebc1e524810f0620383c120e6084482743c1842608548bd437ba4d6431c10a932085db0bb417787a90f764dba1aec47d18950d061bb839b1a5900a601488c8816700a4059432f80522eba194c02918d10b460148bec859700a463142bb8052336215bc02917890a6e0148d6a83eb00a46b841af80522fe20a1c0291721044e0148bf681eb00a461740f380522e02074c0291b89038e0148db6816b00a45b940a5805234c2020c3b70082298405281af08fa038a052ca611b22010453083b7035e11f417280b5014a118425e9492816b0edc020836705e6298405a80e901e60cbc06c80f502ea00a406c832f14c20edc02093a9035e12cc25d80b501d203cc1b382f30166475c23e82e5061e524c01294a30226050c0fa864b008229841db81af09660df20fac42b18b230fc4148c56828745dc8bc853522e9044e6dd8d95105236e207ac4d301ea35bc05440f5a3ae0b44012814316d903ce5308041076e0b2c1b382e50a321c24231803281d3036453085dd02be01041db81af08fa0b9407480e385ca134c44840b5808229841db81af08fa0b9426980b5074a0d9c18888f2816b02d406c83b705ca17740af80e8816b010453083b7035e12ec259847d065e4ea406c82e5016a0b2c07185c323ae0bcc15d830f2926158c11180290166528c108919b235614c48d040e381c6044c42540e388fa038c22740e988c60c92071cc81109502d61db873a80f72cc4605829b1945010602080e908c6038c1db80d928d201e403d87fd0fd5010606c83b705ca01041ae82b7016a055c4a540c180860a2c14b8c0880830edc53080d905ca0cbc26980410222030403683d709324edc28c80f4808302d4079837b28de252c02082cb0a321c2419041af865e307c9d8417980862da414481b117b503463458b0e808700a46d883e7005203446d18db1008632844568d2b1b36192c6d481af0d0e1e0c0bc41af805236c43258da90ca22f6c0c581970332311c17e8d5481a300a46d880430fd23282037c51f0b864d32021c0291b6219445ed81cf0d56366c28f806f125a24c4423889b1b6a00a46cd8db10efe0f040ee864b1b46311c2ec804280df00a46d886210bc6192c6d44043835e00a46d8806f0d2e03942e180432376067c2c64043805203946d880610a9e33a420c8ca10d5a1a5c2c885f10a92010c1d183bf1a56131c19480d0835f00a46d8854f19d2368c03785151b52141c2e687670eea4cca037cd9b07ea10640378b691b5a0044650826927d217140fa406f8052106465083f51b5a004400a80131b6200bc0378f4d1b52011c0d7816d17b603f40e78db504e222544228340883300a40ac8db087fb170c15d43f5805219146d843e78c8a36b21d2c7090a310db64128ca086af20946d6434d902e206403241f388aa07ca1a0c6a70bc61dda17ec69710f90b86328837c85bf0a1469442a5906232d2151c69508a50a763b38c988527534418f42918b02553a146d20d22ae09849324273905a35d2135d4af0e6e09aa12ac7650ec633da127c029049d07163b2876319c906c63288029036200a40e2824f904a2e0a0e2c6510389079e4168b84838b00a46a341b9805206c45a441b3805206c20d0c47b04f502e60cc819518c1016e0c081c480530b7c014805b0c720a9202dc02901720f9c139829100b6193c1ab809f03720a4a05cc3e7005209cc148805b069a02e432782550d4a133c94583f50ab221cc4a1836c81730f9c01482730522016c05c829303420d041464029805213620aec60b0ca500a601482de82ab118c1fe402980520f9c139824f02ba0a8c0aa8471139e0a9435281b3069a03bc0f3818b1bb60b820d9c3e704e617240aa8471139e0a9425a84c905260f9c13983a50d4a00a412782a30e82023417e415587ce09cca3d834d076200a412783f507ce09cc151883b111621c4a3d834d018e055417e402987ce09cc239829d03664a2c4e78255099e0a9414986a5052200a49c7894106db106417e429d87ce09cc1fa829d0d0a10847a4834d2ac221cc4a1836c88430fd41f3827308e60a4c210948b0966129c1a64421854a1a941f38273053a0a4c531889310e609343278254857301cc0fb426ba95e432437082b884cf12bc40781cf0466178c0cb8dd11a5222149c789270842099c135410d8986043226dc47d18d505e62f183c10a0e05e448a435b82320d6c233c1950332310219ac5e306690a1e03e816a83430a1c0d043098e1e0c2220cc67f09b5) (ReplayFast.packedGroup 6 0x43e0d9885901e503c6a27926281d308041ad40e3832a065c66b40c3a72209ec42180c3017a25c2061c94912ae03c205ac343068e4a62052c4b7220a424429b92fc813f0ff402c40838a0e01660749519080e043c02c80b50106027c5f2408380b2043c0418555052a2dd404fc825048d0166892809f00b202d404185550c72029204fc09f00b2449405a80830aaa0296052864b0185029689280a500b2020c2aa819d049a07c2052c0b5192d027e37a80e3014a027c41280b517ce029407180830aaa016404f85951b7d027e5ba8dbd1b9201640418555016a2f946e884770f0e33cc04f81c91a65038e3259124814b016489280b5010615545d08cab0b2a04aa02cc059110a4e3c05a80a5178202d431c80e31741029689280591112248444588bf110a4e3c0418555014a18540d2819b1ac2322425784d11bd2192c0e58d5b04320fe4220881b09da13c42598cd30106155442c81f316a6031c9c9419b910a4e3c0528615034a18e4655882503350296087841680b322149c7810f00b202940d2811d044e1de469741a58b3e066a052c25f016a038a02cd125021e02d4041855500b22f845f2864b066a2f7a02cc10f034a066c892864b021e02940418555032a0f7405a81c30c2203f444288d311860de42a1850b21ca12cc0e9882519e6016469941d3a24a18441c78978834b449444489211956043c65383e90257192c65240e381c62e845f389391605043e322912481c702d41138779176d02d6328842101690296203811c81070294153808327da02d2052c2a71a36212c04184b528264e1c30685430c8a08dc0cd87e3000e0534325954b014a067c4c280dd8162087c3fa40a5854e504c04186451a36212c0cd8543046e1f8c0039387085a160c6a880a501ba133c09540a590960e449348c730eca32aa041c08301c602d407492c71a3632a442581a5021e02920d2c0e904fe4b1a041c0e92a32074c23d8423090e101c68d84cf1096020c27881a5045609b41b2831104df1ecc3d5922e834b06944048150845748c43dc880924c5074e203869704760a9c25a8d1b13a210b490c84ef109608ac0418f49134a0b6c3ba826d1e5a0fcc325834e81070e8c05f884b010609bc6dd8dc916ee074c656426f909631fc4128b75195636e435780ff0ba609ba153c0e92a3109b628787630eca33b20f8c64b1b7903a60f880e8816b06cc05a40e9906203a20f8c82d0c8a066e6e3864b1b7e066ca838d9c8337370c0cd8be7048e07c42aa8dc90d12371c34b8d1b07c2504c656818b0a8623d435584c31bb6146c13687191ac61f7c22087cd2036202c1868d4483e33724123819b17ce370c4188d9d054e358c31c8cad03e221645bb42a79b8e0674444892107d2192c6df41f1839e1aac3e78d351266224c4398dc90f9e34d42638465114a34a467a818b078607c2123cdc710961acc0cd8be71b86091c6ce8d1b0c9618e42aa8dc91b7e358c14a83e916ee2494311885f111e36ec4978cf4848f0a8420c8b76833719446e340c9962603246144143898a0f8a00dd4af0dc21b7c00d40f5893203d48cd8541233903d629f853d2355006e9f4801b003a128a015c02b054e082c12340cba2ea441c2d5917c805300a40a182b703360b42014c029019603d22aecc9d0502310a2acc64502391556628882518a5150e6c088251b0514ae145829716190bbe31f85148187090c0618cfb1ac10bb617782ed0f6e1ec497843d5915a10aa164c2c907a9149e183839a8a470f1c0ca828118dd14862908209040a45d2290d1c5041e459221cc7a7241907360e684391b09110e3b384428a3b082482745138c02070a0edc28103b50ace15983db03ed07d63b281f489fb04940d841e789fa20c40f3446796ca0a5c58d435b86b6119c6124511a59a48b410891888a1f36e43b38cf28a131eac3cf90c48a0313ec27e829710622c7a27ecb69104a2daa27dc2a1052a041227ccc39230912de97f93070a66425214dd19b040e47ba065c1970535032606480cb078d0f5625b83d50fae101227bc7831a9113ce279878317fa0a2c60d44f385020a5c3c18c7c88e711cc2798c028547176415144f586da328a279c2971931139e31f895689b3182c1d744bd97b62efc3e88bd487cb192ca2283e52a950dae23d836a8957472c255907289771b4c12744ab840a45ea253d1c9040a45e224cd047209614ec8264473851611ca0e6c439039a32ba246cd9f1af236940ef8da088e70a0461f4461905a20c466044558efe1e0c696445382164ed20cfc663033d113e34a862314da19ac97d443f832a0a04694442b90b20df2170c2e10ca21086246915c880f101c4168419aa0e101e42c8d9d104a010a066d0bf041e46d2037c64b00de346c32888ad08321fa442f80b3080e108460e8d3719961a4425785bd0a9603342b78911111e09440ca86391a21108620c882500de217c3f484191a3622b431c8d3b184633446778d12883301bc68d8651115a34f45dc8c210d16065c456806f1a3630843f4885f1a72333c2de854b095603343b3882680df01bc456864b1a7e20b469243f590623522037c06f105a20c44568d4880df22b435983f509aa558c13d912b1a4e072c07e8d2d0f221dfc20c8d230bb23484367806e883316f42a5841887eb19444568bb51a2a34b43bf81df07e91066132851f1a41))))) (q (q (q (ReplayFast.packedGroup 6 0x54ca076c709013d039e059938700da11147a48791023e040c23f877f223903665e58b9f17aa04040db4017876e005a036cbfb079a03645d3806d021a2eca036c0d9174e0f0c03640d981b203b2036c0b31e921e4425981af04be052c2ec80e702ea13ac0b88071004607bc009806c83df02cc7a48791029606bc2ec80e702ea0c3c278414b9776041c12f83851616047c1d5913c821b06bc059869502962c2c2ec83c9044e13c49b88bbb17ea043422d8bd0829706bc1268b950506172c08080c7076207bc5fd40ed97ea06bc1268b951bd2072c5fd864b0c722fc45e486a70bc604ac3e88621029617ea06cc645035d00ce05993870555005e23180d901260b9400b80ed00661d3c15e41c7838e494a1f7c47b2a790fae1f591ae86bb31040418c3e868f42941f190b082bb4ce49a883f9217502de05b815c85a3496c23b924683eb07d4168432fa15e0f8c85c4329864a0c9c301834685a341ac83883f320d90b2e022804906b908b682882298c3a41b20fac1f524920fe492941f5834a11dc922415d8aee1492057c63f021d02860509281015e0b2c93d815d00020ff41f0927d08ea41ea0aec0af0ca20b2c93d815d0afe4a0c2c08367015e028494082d124fa069483d822d045253340fa42d19e7a0b2c93d815d0ae615f444f95170c06028419082cb24f605742c080af04520ca2165c0af0c920284940847720f60fcc954927c857710ec16c415d81424a040ae907b057649ec1f9927d015e192495442bb815e057483d864f0825057605780a12502069423b927d24f60574149c6490325057632780af815e028419080a1250202bc83d81a507dd02be1ad80af01424a04954927d07e649ec0c887ab250502be057927901424a04000841707fa49ec93e94cd060610f49429273250e1efc95480a125021c9430a863123a2018c2129550815f0284940844102ba02bc000415d8882028494084c705960a4c0c8858125060d9c0ae91d112e60aec197415d8afa15cc2c0889f1e7a18b40ae83288597028494080b3059649f41f9927b26f20b42165c9730d9e4742149c44101424a041498001242a0b2c059821123064de4263d27b063e0fcc1f7d4d124f90b2e94085d9063e01d4a6880a924fa012c1f9927a8527028494080af87fa0a4c93e40a1898e49f4165907b021e028400083e324f654a41be94cd0b2e012c8c1864d0c7e4a14057912d02ae485412b90e30636091493c840904220fbc5c540a1821e131c93e84b7014202cc2ec812b0ab10286165907b101249e425b810f242a082c10891d1230601cc0be8047012202840af82190c7e0de4a1142d1a306084490a42cb898e49f41fc927b2a52460c165820f24290b2e16582d1099e0004263927d07f249eca6d80b30afe0d9c197928305771d9408941f5a4f2460c942840907de07d415d42cb85a2133c00084c724fa0fe493d94db21c654a48c19215048a0ca40068643125604ac1654329a1c6460c90a82450afe0354941836706521d941e342d1899e0004263927d07f249eca6d90e32a52460c90a8f4d041e091409d82d10bb2194457a44cf898e101c93e44c791ae2024a68831c898b4aa431e81728987043c34b86b302ce058437143d7a4021ec490541e583ca0f5c83a820d239912fe64a882519250f969b487a50f6e1ec49b741d98d2a17649e585910e260f920dbc6ad0bc6076409581b7127d12de328810e895b48343d292008947128c4168356894737644188dae893b192c8dd41e9a166159481a4149804e2eb40f44137800202bc09b81490266444209bd065026e40e2178c08304690a960469050846b08d465b427190b20a9464d4235904a32d20eec12b23ed04c60b1809e812f03cc04b864b16c9025e1c780f30d662ca435881310ca22c040e785e30d3a04ac3108931113612745a18b6b03ba2c5c1388845131624a436484cb046a1ffc1f4854b0b4a2d445b1882303be025c3ef8b5905e2134c27f449987fa0fcc99b406d878a01b202cc54500b1121e2a3805888ef14fc02c44398b9e0162210c5c300b1106629e8058882f14ec02c44078a6e01621fec53500b10fe6299805887e714c402c43e38a5e01621f0c54100b10e463a5805885bf12fc16f411981d2046219dc1670675091e10082468443088426c40938dce024a1c7c04316d1062631b818886fb1c34a22406f80de10aa1bcc6971e9a011c4ad435b8c8a043a1acc5b50cb216c21a3d51f013d0cd6325810e86630cc48a7812f21650cc60a4945a86232c841428b6a85b7192c36186c12a6d0b46059864d00190ade22a82a104550a9e68d8645282607e2136c82516f102360468058849b10b4059826d049a039468d877f054e20945d286450202262408e42a784da10b405980e504ed09fe2e2805884db02cc9c38bb317f61d9421684ad1a3613a405980e516160ec45d380bf29322eea126c24d28262f42126d413104a2f3a0a1c7d500b103260a180c8848f08ec11e8237a8e214ac5948281162d08ae3bf878316990896074820709c246fa10cc07317c644bc0fb40bb86b2149405d816a83e7497c3d3922c80db01b419840a5814a01620f8c381039e046a091c023003a048a0e9c5cd00b103d602c80f5282225120e4c1c90f7210e20e4d1e30f3e47820d2c53900b10676112805883371c4ca22410f821e0df2095c51f00b1) (ReplayFast.packedGroup 6 0x176457b41ff83fe4cca040c081266909ce410830484af42241fc92de83ff4d2c1fc90b483df41bc1fc925083c7480c92e82092169076e8358407248905b60b487b50f364b6c20c908e82d305a41f18407214105a699484192155059e42c84a280c301841ad83c90945058e2ae828b052e30120a5c4730ece0f1c14b8281053904164188825194633ac08281db1b490516835841720e104c682683fd2091040609881010832105c84b4131a5fe425423b9310820342441f0930081f7106492440e5a40210648f840e1a4160824931408187f210649a6406f8d2e078a030c3c500c20c5c070810f0c960f1407280610eea0f9422181cf0c2a01bc07d80810402472c013846d28460f02040c3e5040201bc08782fd028a06ac8e5808106a503ee070810f078a0394030877507ca110c0e78615040201bc07d82fd20fa05140d5816708424ccc85a920307f202049a540e1821e192c1e280e500c21dd41f2844300de0f240b18169082641f4070810105160a04239835d03a64cca080d25d2496105c18c926281c30cbc030c335021e176430a83c502020184a5780b10656188a030c10f078a185407285d9020207fc07680e1026201841f28443039e1aac1d1809f061a05b40a583a7093e125c22383bf105a1ff4401812309ee07bc0c582df187507fe30a8101021e17641e281630b1e4f2c954855102da52dc0684131821e176434a83c5276e0bdc9de873d0e6604c42c741018c2a04040fed4af03b31b544bd954a8203043c07280610bb20f9422181cf0402547c0b681fd03b2109c08083af02c647148e3840720a107f608783c5291217643118a6d276e30420ecc16d021e039403085d908860f9403783c50746052c24f84970882067c1df81d901c2552ca7b841e82970f9422183c9008604140a581bb0256495a0a5c6ab029505b6072806101f70f94221806f07920304145828101f503b62c793cb0162087c2a894af01da0192091c809059d03961f28443039e1aac1e483c5074604940fe8831077e03941e48387104a0f941e48273087e3122072c3bf07460f942218125021e0f141e481fd1062073c30a80e504ee0e3a072c10f079201bc1e2877501621764072825703fe115409183190a5209d490691fd07fa4812091c3e500de043c0b6820102460eec466438f866a0f241df83a307ca110c09283c503fa20c40e7861500de0e3c10084550f22484493490c503f2009ca438215041e118c8ca438f821e01bc0b1816906323d3413a920324160ff495491fa84ef0f4413b42738792355a0fec38f03fa125c224827288970f440874443888601bc230444380de0f2427a443d87f247da1f2c10f0ca20f2422243df905a01b21e8c5d904ae039408043cda28640f41fc9148876f47c48fc83f920b90b86170934f21720fe499b43b1882e11dc85c43aba6c2106485e43a9882e11dc85a4385a16211dc9974353a0e6492c1fc9254865f0f1418bc277105a0d4a14ec29d18e10b86170932d080e428a170c419065d05860d2906e80df0c5c416806f07aa1e440b0810f08421acc1e286230eea0d4c9b4406f8f0601ba0b0c06f0f06043c3598161272213542ec82e1276a0f543c884c302d20c5c1e28645072a255c0598775074e0a5c15e864b07090e9e83a9257034a0fe4932924d0c9653da18bc10f07aa0f241e283170bb205843c88455276a0d6c1ca877504ee4d6c1c9c12b09450e1693490c5042a0824107931f242246e459c81c308ae112a1acd25f042a42da18bc31706320d6218bc3c907aa11543c8810f078a0d6418b82e10fd21dd413b80b3218a49a410a931e86b30f241ea84550f220f1408787e90eea09dc1f2415982b2043a168c17d04310af622183c684ef0f241e28271838a010a133c4ab04ce083c101905e84cf14748b541e985a241ba0cacc5f032a071e6b681971861038e07183c6805310bc25084130a1a1b5401481c703a60ea410281a50f564d2c2f59202838f00a4209954f0942003421781e9041e074c92d40298a1a1c5c209954f09421c6c0068029038e42f481a907f21820fc440d9071048a30c20e3c0290826553c250850d0e36145400685dd0a1229441df816b07260f7a014c50d0dae1b5436c85150022004c250800d040200a40e1820f27ce149413381a5038d099e36086c3094e3ca4793805c83d307a485e422f88f6503a0f7c45907a20c341808b33117506de1388281051631020d7d54f082605d2044c65d011215ea068c0d1035e49241f19252835f105c1fe924482e348e491b83f32479052e348826682274c4497f83f3260d0436a15880a82070fcc84940e787e64b8a068d251248e0fcc92d40c7822603446f4810d018e040c0738bb0820702cc1e485d909e2089c3c8838508424bb43dc880926c5031e089810d0166031c1e485d9044e1e441c2842125da0e9c5dc40c78672044c0688de9049a040c08e85cb0d4e031c0364113821a044a068c0d100da20945f9410d904a01b2079c1f91292134442c86b311d5031e412847f17262ec45d283b1018e132c11740d1839610841ca812b01e602cc08780d10bb201b4113877f0f224d32068c42101ce043c081824d00da192c412847f17262fbc5d880d11749040e13b806c81e7216408181b301e5040e353861101fa01b43bf8359122e211431085e3104a192c5f741018d2a)) (q (ReplayFast.packedGroup 6 0x1ac4087425f8d82043a12dc64d021d0936323810e84731a4c08741c98d66043a0d8c6c5021d06ae361810e82df1a5c08741058d2a043a074c74901ce069423b92d281771d6405d406b821e110403082150416144484491df008e01ac16840c58efe01b205cc10f0d2a1ccc17b4029805202e485d8417218502e623b841926cd00a69a090a507c24ce200fc3fd034a42ea00cc25f0455002e087800b092a19b4245801902de194432581c3003e00a405c806102ca057c27783632256188c3ba80b3018a0d440718eac818b02cc08280c08173122c68081e68053043c0b780190ca2192c2458d010386111427d8ead01d220c441680b9038d007e08780190ca2122c0148d01003d00a6087816f0032194432581c30016206424a866d091612443398d0100ce079c0308623064e0c84059846329a200a417a87750942364419c836312aa126c1cc4029835600a40fa820f1d9a03147644029aa9e00a417188e31d9208e476041ab9c0200a41c7416f821e00640058819102e19b424584910ca219143258bcd08162ce40b780610c464de405984a327d209340d5885b02be05f42358279080a0c7c18287d90a06073c0e441ab835606c41c7424d801612444048803080906c610a846b070106ae78e8e0907f23c820b7c10f0ca2192c59c955503ce007e22284fb011a382200cc10f091600649c6824d179a043c9c68665270206ac322816f04b6013425181b1060a01842a7837100de073c3ba801f1dca1ecc77e401f821e1914005848b092201fc23681f9003e13fa0b7c10f0cda122c0b7827b198e07ea0d8c1e7060a023414481b11e9e3822126c10f049a111200cc10f0c9600620d8c1cf05123b6200cc10f0cca4e0400c81b1046219149f4810f0cca096c148866d09164e0402680190362521c13d82312aaa0d3c08e835d049a439427684ef10120cec06e83ed076e1eac77e435d874611141ae838e87472064248867300cd0e660fa838f041202344688ef104720eda1c7ce1f1c4e0fcc70d4019821e199412d9381009a122c030837101ae05949e793790032191418286510c96128c0598231290e073c9f48e051de20fe4776405b8cf6180402d438391be043a1c0cfa71c2e0fe47d1431b8636079a1b7d26d021d0d7604681e6865f0a842064325a3de47dc1f9920086370a24182c46109e907fe13f81d303fd0be639e8287a7ce018403b8286855301cc0b542638fde299a0f6c0610989077ea7b81b380c2012c0f640ff87c6416206ec3a304c604940d9842d017e13f412682a9023a037407f81b8829f053c83740dd836613f415481b9077a0f0c1268125023a2744216804d017e098c25a8d1b21ca0a9c23882ad097e037489687910702443c325830503be08d206ec2ad20aa192c11a831b05f20c9406e87ab20bd0c964058ce10f9a31ec660868907710c6e3fe830120c6106c82942f9a0ba0ab60e884be829f082c84a40ff81fe0a240a78932855319140d9426d863a0c9402994e084c706cc092808d0362093212fc2890701063e2f1818e84bb368c4168dce84874edc17641ff84da2dea0f6c05102e9075659c9554816b01cc05a4169825642b2083d1c523920fcc8e140eb9872097206dc4e101b6100427183f920cd036e20892ca8113180c04440198d2e122c24180192701030e0b481fe80af1a5c35980eb01b615dc09e817d03da015c06140e7a10a421c1f9908a816b139c05440a78d2a215201ec10f016a00f4189816502be1764053831b060e02cc399875100c2192c3228859028e4ed4034878b27721e443ad82ad07060fbc242842305b6102c07b84a301d210348b540b5807a043c0a385d902be01a405380ad8c8a1b043618219004606146f8403d83aa23740af81d7007a02d4056915507e6452a056c06111ba039c1218165015a0c3c08390fd26a60ba4955410787e64a9487a83992531039e07392f0815b088c08388dd048601cc0b281250f7243f49a9931b015a1cc4108886b2366097ca4780cf0c8a176a121d2c107e64ada083c0b3019f176421540b580c24b643dc933a807b075446e822303ae01cc0b2815f00c21cfc17c8303020e00f43dc92d8807b018417c873f060623740b2815f024a1be41f9914b25c643d494c80b5261600f405695450076137c45388a90aae0aa4431922101660dbc0678211111a090c8d280a3081e098ca51410780c20d9c978933b21fa455408792ab09ca041c41f912a820f0d0c030812509e231c408382a883ab23740b2815f03aa01d439f891f03ae0d74197944f2416029c092810f04ea082c181931a865f0fcc197435d80ea057c48f816500c24b648a290f123e6098405382f925260d9c1a18b970606082c981432f80c2452c8fd8261014e43d497182f906ce02d45cb820b06064c2a0ebd24b24c60fcc92a41d582ca057c0eb8061024a0cbc1f9914b25c6495487a92b703aa47ea197c061024a4bc493190fd22aa4d4ca2792c1015a1cc443541d780c2049496c914521e2492c99491f303ae4ad2195c06102e90c5e18b832b26a60f8c9b0432b882e0fcc9a54317a6764ca41fe9332861b41148c883f9231d0b7e81883f921dd0b3e05982150422429c8d080472259071614781c502f10a763ce82568103020485b425784ae4b5214bd30b07f24c0a140d03b226a0fe489b4277a8d24fac2c942758166) (q (ReplayFast.packedGroup 6 0x3c07b86d70db2033c1a884ef01820ce413d82bf01e71f2c1b240c18db21ff407c84b708ba1b5c06780c102be0afc1b28801030d03069db80cf00c211741ad8151021e109c1aa8774813703e407b87fd276e00bc0678061002214541a884ef0182042c0af809b00ea0e6c1ad80f2821700bc06780110a2a03049db806102d607d4088835b096e043a07cc6d5017503de36b86d5019e122424580f721924f9c6fa863481ef00bc1a887fd276e033c03084b706b6200422e814d09e2134c26a843101e6104c3ae802a81e70184087815081d3189c28b40b7816e45e2073c3d50f21036e06d80f7080215a416f40df805e0be2060c011003a01841dc810b055102ee0178286816f45d41f9917280b7097c0d58013002214940078364809f118c4ab404d80c2057c293402f84be06ac01780b70dbe01341ad94ae809b00bc067953f00c2059405d8249009a0d4c3cc87b32465013601780cf2a7e01840b280bb049201340ce87b300c20594067802f017654fc0268249009e1e9c07492f0809f4dbc9ad83f3268501360b280bf019e16dc030880310b20d6c25b833510121ff422e804d000a0dec07b84a30086203c40e805b009e20840dd83d51b4a178c49a830480b74c7c10a90c4809b09240b2815b019e018406083d50672013c26a805b00861d8c246402f81be058c073804d04920594030835b096e0cd440488031a12117427881870dc21b9c2f4878b005e013c02d804301e60854862881b219503ce98f881b2649016e06d84e525a1013e03084f10492059422a811b01b604ac1fd402f8492056c067806107aa0e6c21382e7005d01361ad80e701be05940ad80611a12016c0268281066a20243fe87cb000e1b8437387c90f16013c03f8085096e0aca042c83f0671013e18e839b009e0d0441083a6809b12dc026405b80c2233a026c16501ce342406f86750ce6056c22e83351012200c0158187009a06040e0805b04a61f24017840505f60212073c0df0cea19cc124816501ce07d4a8b82f281cf0d6c25b845d01be09240b2835f01ce0614079815501820f543c880610f6603a43cc92f28183033c0e2831f08e61d8c06040f382b6033c03084f1044e0d8c079842903ee4f3c27784b301f10a0633a8673050905560b180df01ce061425b845d0cea19cc0ad81550672135419a895719be183c405828108d6016a140c3d50f22059403083e709ca11543dc80cc82ab037c07384b703f219d433983350f96183c36c86e702a9039e1af84b708ba058c06f86750ce609240b2815b00c20bdc0738267009a016c80d82810609039e030816504921ecc07380e9041247821afc0df05e752bc9f486e1003a0cd428b4281850209840db83b685030f343dc8280836f1ee4074416381be06dc42c8162836f033c0b284b7101211742a68187866a0d6c33a867305b61f2c0154163819e037c0ad854d02c609e419a87ca82c70bcc18f80cf05ea1d7c06f85e10492059405f85b706b652bc0fa818704b61174060847302c620c42a5880f0d1a1a9c49a94d304662ffa0c3c0cf05ea52bc2a6835f06c21d7c2f085170302061c0db840b123506de0b2824903ea02fc1e984b7063e033c2db845d018206dc23981631062203c3448851126a321a179c0cf0ee90a162ff860e821f117406781b7072a11cc279810e81bf01841b280030ebe01841b28003090208ec244823d019e13bc17980df057a0e2c13882850f663c42179c33506ca090411d823f005a059425b845d0382093c179807f085b1224247823d06b61ff445d81f885e70d94030816508ba10b4a184249819e0184a7d954f05e6014415a86d7047202dc12f85fd04920d9633d800b8906002a124c23b0902124c1b28248885b1ee43d583e686cb0d9407c442b98b61f8c61a4423a38e108c8e24427836e11cc060839501061d8c994442387c6470a1cac12b02c50e4e0308421072a21641c9841fa5be1ecc3d387b926964d3487393488837498c92e83fd24a90a7625d80b282db05b404080c302da0a72208c21120950f968d58211262107ae10c810b0571049e26a81eb024d0de61f28379082e0f8c9ab4379a65a0ff499f40d78046035c1bc42ab855646aa207d1ed07fa47c21fad05b20ae105c82e43b1a1820ec485143eba5be0fcc96a43e5a6ca12649a74377a6a24d9c1f99338862308f417b827b00fa18f426b87e12a2d0b3e18f8774851702cc108828b059d0aae8d0828b87e6466a084c061254e04240b941c5871607141c58839051609c211bc237055501ee03d8305104a20b40bc4283a1ca13349c5407b862201ec147828318910d061bb83f506810cb619683ea84bb097441888251b490f46082824127590c461888b30821f020c99540a7814e043a02bc057021d0e9e1d3810e84eb09d408741a7834e043a05ac0b5021d01be037810e879341f408740ad815a043a076c0ed021d0f1624e810e81e703cc08742a7854e043a1bcc379021d086610c810e85b70b6c08743bfa796043a1ddc6cd021d0bbe177810e8773114c08743af889e043a0cfc19f021d0bf617e810e85470a8c087413d827a043a04cc099021d0e8e3b9810e87331fa4087438f8fce043a1c0c9d1021d0dc66f4810e86c71844087435d9646043a1a8c423021d0cee216810e867344ac087431f8a9e043a17bd3b5021d0b8e7a6810e85a3) (ReplayFast.packedGroup 6 0xc3c18a81eb25764a7c973817707e200fc0c688a311521e4c43c92a503464534122815721ed02eea66804b26324db49048303061e3d3c18a92bf000207ac97783f1007e06340bb88a311521e4c43c92a50346454c122815721f502d68d483fd236100e605680a1032200e2056c0a1003e02b41c283f3034a429200fc01f21620f849a840ad866a034c01c40a184024d6405090c307f2101c9a093670356001c104820f241e46dc110860b00aa05f4148895a81434d6405080ad00064d9c1f1934100960f12056c201000e02b49078073012230e48db82e322020844122931d062a4bdc2728141162e119422d80b5058d02b600381cb0406082c8db931d2aaa0c54181807125ee4b0c8ac82f7026a0dd42728261164a2ca41f784c881434d6410080a126ce0f8c9a0804b015a44b42ce9158815b4d640509367000a01843da92f6814300141008003000e02849a080ad241e02440398f4f236e30e4024821122020b8c957931d048a0d2c18a84f9078d02b600380030406082c8db931d2aaa0c0c18a830f00e24b0c97b92af076a4562050c0070402000c002804b299a3d3c8969377241e0bdc8ac881b0406082c13091b7263a2cbc3058315025204d414890ea813b47fc04891a8813747d4048919e80d7122424084ed048d016e0ae83470832101c997404d800601841ad84c5066a016c02681b303be0f14137841a80b7000c030835b098a12dc22e805b0732112c1ca8421083d016e25b845d06b6000c1c98061098a0cd40d7842100b61e9c3dc87b300d64d8c6c8936080d712dc22e8003101201ac1059203074a4812035d31521ce4c4a02dc35b096e000c030806b00b62024966405b800601841f592e8809b0d6c001839300c2131406888090ffa0134210800700060344211833500c2491c916923b03de138420e830705750136001806106b61314068819f07760a8c4d1842103e5008e00193b700c2008c386816c804701849db8022807b06941fe904a80770184121402f805e1ee43cf92e4805f4d543d392e08047035c060803a804308e412f85fd06c9003e9a983f92179000e19a84b70046000c0178061001e0d44010815f060e0fbc3c84021800600bc1e482e3063e008c030816b03522024136400f88ba000c01080e9005e018402681c316720b5c00780230006216401080e9019e1434017806100b600f4073831304e20af40e2838b037e095445e8885271e2f641ad815280b7008c0018147019e00bc030816b05820d6c9dc82da809b11740018859004203a4067850d005e018406f804d05ae11ac02d83c104e2036c12e405b80460c4c091404d800611740118859004203a4067850d005e018402d809b009a00f4073831306ce052c260922922de15a4217409b8006117401180cf005e018404d405b8006117401180cf005e018402d809b813605ac1608079001e06ac12f880906ca4ee40c3409b8006008c0a380cf005e01840af809d001e02b202dc0230006008407480cf0a1a016c026c8090055000e04d80cf05ea008405080650eb2008c42c80610ebe000c1c6850d059e02ec0d5825f0ffa12dc1ad880908ba0d9416d81870f96057c189804d05ee048c08780cb000e089410e92390c3a4702050c0cf0a99026e06780210a1a018404d80a101ee4be496c92e307f242340af85ab227503de050809b00c2033c010850d004600bc3cc92db21da4b949198569101213c496884e302560d6c6d040a18f661e9c04d80cf00421434011802f26b64d0c88183f9218a057c8ad830706264b1417492b08137008c017806111ae530c0b5402380c2026c050802301be035e07b80c125e1008e050809b019e00842868061004603dc06b87b3217a4cec1fc935281ef03043d3936e81af008c06780210a1a028402dc7b30079008e06780210a1a028404d802f00c24bc487592d7033a4b8491780c10ad2057c0739139004603dc8f0826102560d6c657402380c2026c0af913901424bc406080e7005e43ac06780210a1a4b5c2b4922f1f1a097c0d583652ae214b402d802301f24784130812b195e093406b81c12316300a07cc023019e088c63b845d01ae0e8423940a18136033c010850d00c20bd407480a125e602ec0ce92e102be16ac89c40f7844618a40c282188143033c17a80bb00c21d7c001802101d2026c067850d0f4e4d5499e83f9217e06ac12f815f0a9a1dbc3ac83650f960a3417b8235010632c44128cb28137033c010850d00c2026c3af82f5014203a606785188137018404d87ab007a037c0db409b80c20304030803b8f721e7c97c402180c24edc3a880c101361b54379802f024a028401092f326de43fc9ba80d30e2a1c4499e92ad26e60d0ca1387bf114622a4a8d896101d24d5439683f9217e057c09591570fca00ec41280830fa503a6a688529064102863dc879f25f2034c96d847707e6423c29492e480431b5437987a725ee4bc439388210e2a1c4405092f505621efc3be80210c2a04aca5792e081831e643d987ab25e5026e36b86d9005e033c03080e904be026c241848108f61b5c36c802f019e12dc1ad814d01ee030417183c905b60d3c29240f78dae1b6401780cf00c209ec09387cb00b50306030835b029a142c04d81ab090211ec060409b84be06ac36b86d9005e033c030809b01d3145400a80e900b5026e01780610136)))) (q (q (ReplayFast.packedGroup 6 0x1bc05d82c7040e09fc19240e389e20bfc09d4047802612dc1ad80c7066a0a9c0718147038603a40e4836309a213c40d884ed00c204140ff847d006a104c648831901a202ec145804681d3009c0fc83a11e9d038e25b82a700260d6c19a819f09e2051c03081c300d204140d881c903f24394259814901da03a42c8401389e20ef400940cb82661d940714013896e032c1538335028e070c1ad80130d9e13c400180c702a221ec180880b0206046c9ca833d06c5040e0fa81350422083c081869a82a313c41e184b701960a9c19a814703860d6c00986cf001606ac12f8003018e052c0a8802703f20a0c3fe83232a3e16a40fa8135000a148c3b2813282a308f41b184d10aa62cdc421867b19be0a0a0a5c0030bb9051e1ad84b70c7210540fc401389e2000c1de80128197338c0a587f906b643243fe837109e206ac00184b7018e0cd40a8830b05fe06e46a2813b0282051c0658153870212d411880ea82970dc42788003096e0d6c063815105fe04ec0a541518f2207940f8822b00320a920a5c0030bba0dc4278800b0356097c25b835b018e0c6417f92a90372202c0a08147019608ec1c0833b0aee50ac16d40cb800612dc19a81d50195051e3c8811f028e05c410391bd06fe442a0a3c7910422080c00c91ea81970d6c25b83711182031c9548791019600648cb820b22d905061ad8335288a533436c86d50fea202a09dc2cd21c9004e12f8f4f006a004c01384cd11d504d601586cf061a07d410a904d208e0fcc8244133838e0f740cc8194826301bc14d8207081d04be095808d20d9049e830820f22d904960e782ac807f00fc01e411b804e07e42198113a72a202a01fc03f101a0814109840723cd03c682e83fd20b500fe01e80f1101a081c82e83fd20b100f601f803d2346101c8d54069816607fc010c02100d103a61e2858501d1044633d810f8c1e0624405403d807e00f41f091a0803f007c9b390c3080e4d62085c42b18c1008e15a802280df01bc15540e587ea039423b83e123dd03fe07f90568207040c84840fb83d20f8407d40f9880e069490040f7848e3c52078d09521260ff484b40e9804e039e0e481b0817702ec08940e180060184057c0af04ad037e0ed83e3083241b205dc0bb07c6105c98440dba46e0f8c91c40d786261022067c00300c20ca2061c0030366552a05dd30107fa4bf205ac105036102be05783e30832421a057d085080e4b4a056c00300c21eac3d992e8813b01843de92f080fb000c03092eb0f724d82023c3e5008e4c441f2820b290e4802034d095082241ba010c021232608548bb4021841e084c91d400f82460b1a002c005001e008403e80c28043003c0028021215642d41fe90bc804300841f0840726a500869b081a52695003e00280030042027400785dd00d202bc0018581096e0d6c08e80c7025601b487a882d02762c02004c00b0356097c9bc80550c1616042b9896906ca1b640048181049a145a034c0af0356097c0348201041e02b49bc860b0b0215cc0048364815f49540d29262815b46cc0d291a4813b12dc03e800506a6008404e80ab86b6018a04ec21510120a5a03ed52906b612dc40483c100c7031c222402180060014855835b004100c60d5825f0a2a143400986d90dae11342928364804304ac08e400980aa06044ad8a00800b03040028009004242f4284835b11e10086367847724c640140d5825f00060084097813b22aa43f403e831128d1008623b80e1200a06ac12f80030a0a0c442ee84b704ea03c403e82768013030400283a90755001604e8009015602b406780bb29a24b0403480b50d9e197c9058005084a018c45888b527e6529c010861505a21894057957b0b0e547c8d990fd255625b401886f30daa0b149f383dd0461008632f800529a24b04367920b00c622dca5e806900424d840fe863d0c1645548d98133106d02ee05d80cf80124cec060c35b1a11027600480c126763424a12809c818306b4177801127ce1b54057850c815740147e5870d01550276126809d016502ee3868d0927de0044057954a80130024056d0a100bf0d6c05d400987c2002402f80ad035a01a401081fd0c1646b410286cf240502b602f83e100d218c4056802103c502b69bc826680bf0f8403480ad004202d405d8615015e18bc318951f000a480c0008cbf29a2017c37d92bd084a018c45888b527e6529c162957b03c20f748d6817708a102ee19a81fc816b093412d81d906b902b6059825b052500860d5825f0ae600841b2862501434fa4a57801d053d002692580a10d9e47cca68865f256a00143cf842500c64d0c45a91d711e2529c8a2861504c20022050c6cf0139003e007933b21420694994400f801e11dc1f990aa813b47cc92582092141026e105839f27e901be03783fd082e4662037d1a307c6467201fc131209500e60508039007e0ddc20b83fd265d00fe01c80ad0142000c003803f07e601bc98783150f724b9a037c20b0422027201fc003007e4c141058211013500fe18a87b925b900e6056804b014200e401f91bb000a01bc3d6935080df02b4025803f2376001401c80a107fa001c03780b5263101be0258211041646c4904822108f201cc0378f4e816b0c543d792ee807f001c05080390c1602d405785ed015a533402582010406084405d83fd26be47fc9878f4f0606) (q (ReplayFast.packedGroup 6 0x1d240a58021096e02cc009835b066a029c0ac80ad039e103411a8c991942136c2f180830d0e02d449183e90bf20a6464340b5920a243405a8b290872023424340b5863e0d4463880bf0a96045a056c1670239029e04c88030296008425b80b3001a004c1ad8335014e02f405680b51b42369c04181d3248d02d625b800d016600840a580991006029c05e8013066a02d205ec803001a004c25b83350316081c08c80d7014902d605981d1039202b446582d91af635e46be8c330bc61a1c0bd40ad839208f41058383033e09ec05280430a260c4c59940a7829612dc059800d00260cd405681cf046a2ffc64c85e3032e08cc3478083194617e440886a91942247449280a7095e2384447820b04a2156c97f40ad80260d6c1ab8dae8133052c006809901a1029e0e7823517fe32642f186890b2a020c169409d996220a46594099801a052c05d8021096e02cc105808f88420c9203cc207020d00860a58020804b002c0d5825f06b60cd40878364804312dc059800d06b6008403980411e9e00d40488c390092009c26a82e300f2025c40187fd0632023c18381ff086e000401282cb065a0324869409780de08440684025896e02cc19a8211085e03440128319074a07ca03cc4b7001a004c19a80bb00860c6404780ed02321fec91d4043a326463c1f191908083004c0264021896e02cc006835b014a0104030832b02e602f403c802101ea084406f40418086003404f80a5096e02cc009835b066a01a40ff8097074a1dd40f383590082023415b906e8087003404f880305c2029400980051036010c25b80b3002607fc0f3808d20de13ec271817902b20db46da409792ae07e40ac9422808703842708042811f1ff4401812307ee0bec117408589c2046203fc0f120b101f607c91f907c247da007c00f0f6e1ec404e405d8842017420681cf03a220c4649405d87ae1eac9014047865a35fa007c0ad00f90036023801306b612dc19a800f00120034018807f00ba0df401d407f8166104c015405d801e002c0d5825f008e0d6c19a85730cf6017400a851719be1f14405405d801e002c023825f035615cc33d8335096e0d6c00680310012004c001954b0db2145c01fc01d015200ee01584448063002c0d5825f004e552c28a86d90ae60172006c00f001606ac12f804706b60cd401d84d504f60ce400680310ae60442006c00b0356097c001833529ee00342b9833d0cf6024c3e5403b801e097c001835b096e0cd401d808529ed00ee25b800f0006097c01d804b055d00ee00783352a3e0d6c25b8323064e00ec01f82f712ae21ec089403f80060cd41b9880b067a4e5201dc389071d003e25b835b001e00fc0e4803b00fe02164ab827904f6135c19e407f866a12dc1ad8047001e00fc0e4807f00760e0ca8f80132a9646ec28a86d5011e4edc0428cc704fa0dac1e582ec810b02a4191832727b60e24042408f820a1b640e485790b0e210c3e5851709ae2cdc13c403f801e072403f803b066a00fa03fc335016a003201fc03f0096135419c951f067e0cf201fd1bb0a2a026409e80a68077003c0308335073206ba007c335001e01d4a7b954b237600ec01f405f80da1f8c57f403f866a003c03a94f700be004c1ad84b7007e04740f3806301ba0c14144807e80eb014402a82e2807f0d6c25b8027011d003e25b801300ea08dc02f83352a3e0d6c0718051009601540138069020a06c4134812d012e00fc00791752086101c8bb403f896e00fc1ef40e3896e004c03a823706b6047402f833529ee023c03f80dd888a073c182408f866a53dca8f835b096e046c7a7832280ff47148e483fd238d01d60308335036646ec06181df0485011e19a951f00260d6c25b823d048208ec11f86b9008e07e403f808f046e000c0d9802d00ea093c22e407f86b608f425b804703f219bc333805f002601fc04481b0811f08f40fc8481091e100c76b8eab1e160da478a4089847608f4001811d046e3b5c2528f1e80ff0cd4a8f87fd00fe023c191407f86b6011c19a8011029a552a023c23f047a0cd4a8f835b096e011c01382b903ee53dc03f8322808f12dc35c80131ba60bac047824f0889004e1ad833501c607f4074885d01ba011c009808901c903a606080e2811321740238371096e0d6c063811d024a0d6c0718335011209aa071c85d01ba011c1b88013096e0d6c063833501d2027c3fe805b023a038c075812528260f3a075c0eb23de10f482d40eb81fe101c20c91ec81c7029440680e301d6084c07f40e3841a038a074c85d01ba011c1b88013096e0d6c06383352a3e03a43fe952902460e04406811d01da03ac09284cd075903ae8b28407208103a619a951f10ba03740238013096e0d6c063803f00aa53f4aa5880b01d2504c0a640e98386515c2588b4481031ef43d3808081c718741039048806f038c074920722ce47bc00092090f7e17d401b40e981da0f8c8b140e3a3ee03b48b240dd89e2038c25b804700260d6c0638335063203740758141255203a2075c16f02a5037625b830b06320ef4071804706e2004c1ad80c7066a12c408e810302de0cec06e80eb1a8a06d41f6822b00ee1e44256832507fa47f2081c35b096e0c6419a81d52552011c00984b706b6031c19a846f288a01bc05d820702620c9420b83e323f1038e02380e281db09fc16340e98386) (ReplayFast.packedGroup 6 0x10c17b4047856e0312021c041006e0004010800306b612dc25480470431010600984b7088a00843fe84b7002600ec01b803f000e0d6c6848003023a016c02183190081016e25b80130002008401d8037007e0d6c001811d066a0d24199938703ce0c1405a808d070e1d443a784dd00ca2254164808b0436021410b4043823e44541399232807f000c02d40378042097c25b835b10061ff401b83db012600fc16e80030026010c02dc31b0889010e25b8021000600ec01b825f06b6200c3fe83db012600fc16e804300260474001844503ce0494152404386320c1c12c839a807f07e41d181fa806f1ff401d835b004234240098003023a12dc0218037007e1114020c12f03cd00fe18c8115006900de02181cb0042000425b835b00261ff4684803b006e00fc02085510a92000c08e85b7020a0cd402d838f01fa019c222807100d2119a038c29505423104034c12b04c9019e1a8847d00cd016e013895d00f5010e01084b706b6004c6848003023a097c16e805b0086111202dc0b502564712021c0210026000c18d403f86b600840058003002612dc19a86710cea1f2c28b82db002a00fa01bc7fd00760d6c00080211a12002c0018013096e0cd42bb80370083002c12f8003020a0d941e8823d091208fc249808927562a0c0fb403b86b600040108d090ffa002c12f8003020a003400984b70e66439c3c893b90f1615442c9803b06ca0f4411e84890476120404493ab061237940a4403b80020414006802121ce1ccc3c585510b264ee41ad80130006002c25b8335006f19d43e5851705b6007461c803a804300843fe880300260d6c25b8d09006e01b4020811d00862c04095827f269e4d44410934d21ce2f6c40d934a808712dc1ef803780820004082835b006e12dc02180e703f1011e3a78751069a072411e8105030a060c5578066808700341ad80211a1200dc0218001008e0c0405c8081015d011e006835b004200dc3fe88030002041425b87510e9e10b405c804705aa048402d83d90cd206c202dc0430002004c0328333060a079c1e582890271011e1a68001020a0cd40e484d504c61f2c557806480870084000800d06b612dc0398f4f006a30e401384d5060e1d443a783bf04c606f201bc35b004234243fe800d096e0cd402d8041023a01c403b8037008e010c10180db066d00de006802100b612dc02087fd066a01c403b831306b60474684880300d200dc1038421234218748d84069801a008402d84b70082000405c833500e201dc183831906b63424009815904b203bc1cd806880ef08c4aaa40718042016c25b8041060e1d3c3a8831306320d6c684880300020034009833502fe048c5268b33225a07541cb82f7047612e405c897d00ca0ccc034c349016a020a02dc35b0042342400680eb00b60d6c0098001096e0e6405a405b801a0d6c0108d09014a03ac106820b0ffa016c114811c80430034010809f0d9e039404c835b001a008404f860301ca12dc036810100264324014843b083a2f2c02cc8290765008602c8021001a0d6c954808f017601a425b835b001a4aa405d8021011e0164051809702fa07aa034c091012d016625b835b001a4aa4068806d002601645eb86a9066a2f542f18021011e01cc0958621125a211c22e84210efe30e458090f30252050a02cc00d0176138c068402180b201dc038800d096e008403681cb00260d6c06882f708ba04744168b01173e09fc0958261228d016625b802100b2117461c4059800200340cf83be804300341ad92a90176082c0684001801a0d6c25b80b30002027402c8021035601a49548099820208341058145029d0086000835b2552008412f8003014e027402c8001096e02cc009835b066a006c07b806b041a381a010c00106b6432404c80a7013a01641ad80010c0612dc059800d066a008405e823d0392006a05ec101041a10ec0e680cf03a6047484f81cf05e102d606e84a2814f002c1c1409d8d9e0002034c35b0002504495384b7066a05bc0d58b39021201a202cc35b00b2342400040998182000202cc001096e02cc006835b066a0084072800304be06ac00580590035021e16d818119be043202cc06b1dad0086000835b2551000602c800d00420004043812b23d9021e04c814b0042003400080eb0632016404387bd03b9021e8ef83e323b9020e8ef91dd07c6476a02cc35b0159011e8f491e707c64792000c4b70166004c1ad80a700b2011c00084a3066a073c11a818f181220a46054001808e016404c87fd004212dc059800d066a020c05e800110fe070a041c01306b6128a023c01306b6128c04180018132003425b80b302961ff40538001014a016c10684e10c3a03840ff90a68003026425b80b303a20164401814b00260cd4189804d03aa07fc06b8001008e35344128d4e810712dc05981cf014e008404181c91195020e19a808304690166053814b096e02cc1ad833502b202b40e7823500b2020e041809c80b302640a58159066a12dc059835b015a073c11a87fd0042003402c81cd19621a2405a4059801a1ff41ad80ad017a062c0ac8335039e08d42f187490d0e17e4491890500b2021c0e98486817b02f430e92fd040e466205ed305040e467a05ac5e30e9210ec26d80b50bf2248c482830700b3029402d820d0c3a016205ac18b06dd029e04c87fd1006))) (q (ReplayFast.packedGroup 6 0xc000880906b60cd40048007001646ec95481e901f6051200ac00106b612dc5b7400b86b625ea003c009000e000c0008809066a002c04f91bb0b0a01d40d881c900060004404809f00aa00f419a835b096e009c00780b508d2117c092821c801f01f403f400b8012000c0008809066a066c0684009800e000c19a80090016003c00a801900360ebc209401b80022024004800301a1006600088090012002c001804b01a1005600083150006201c404835b066a0474006801308d6118c1878367002a012c1bc8317011e01bc2c7881b073a07441ff401580020c5425b847108c6003400188090152007400a82ec801f002c0078006802f0de41f8806e801f011400083150006202425b800f05da0034054846308e2007400ac35b00022024007811d000601740e480950f21002e00180090002202404f83350016553c19581ff24a2058492d400b800600040cf8009000a202404f8335020a1644028954b276e1e641d3400980060004404835b066a4aa40fe819f03d20eec0f681fe800f12dc05540038002202425b80070d9e0cd41ad92a927d20044a5786d52a96002400a81ab04be002c0018311004202d200ad1c9238611dc8284009800e0d6c9f48335096e004400e81ab04be002c00092a90012028400a83650aee256c59c8017000a000c08e88f10d9e0c4402080c708be04943cc8126802b0cd4003835b27d20044a5786d52a9612dc00092a90006202411d8014802f0cd425b835b04be06ac005800700024aa400493e9002252bc36a954b003a028400188090b0615d44ad8365002b2ce4012803a80134fa4008801b048208ec11f829d167200b2003c001096e001c238803f000612dc004800d04be0b7425482f68013001c1ad84b70012005c0318019002a0cd414882e30006140200ac00106b612dc19a845f002a0dc200cc33501a60a4425b80011012000c1ad811d000a0b8c0128031046e031c234845f00563d243c880190f560332015c12501961eac8b44017800e00240d58001100220241ad84b7005602b416182e306de018c01c802f16de005a017c47b04be000c000835b096e0684663846300ae069a015c35b096e018c004800700060004403880110120d6c19a80390042118c08e802f006a00ac0cb8037054231243f18c32806f2c843f18b14805700ac1fc81a5233900d601a91a3209211dc8cc4035841e42bc2fa909c805f119c14a810a804311c40004017802e14840108203209100ae82683f3208d0096000835b096e08f411d8237018e117c0fc8ea68013001c001800106b612dc19a8063001208ec1238469038500260008809096e0024001835b100e04740038801066a11ac2318471038608c4222944b0072005c010820903a242a4857909d004a0b641508b5f16ba2d3c40d8850804b002c1ad93870f5600142ba821f05b500868fc905908ee47b200bc61d076e06941f99056800f000c0008809096e001c00981f500131ae40044013800212dc19a846b00ed001e0008801000e000c404835b0026005c18a811d0042009430e87b924a500963dc91c8804323648df4017802600044008007000620241ad84b7023a08b40318521034a129a009c003000220241ad84b7066a00340fa8013002b06ac12f895703f2552c28a823d0db215cc079401388c60002006c00106b6118c01a400186b612dc009800d000200840018037005e00ec0128575005607d40eb804300e600d47a78015004e0864254801705ca0d1412587ab0f324992021c335096e011c0108003005e00dc006802b03ea0754009804280570084000835b005e011c0098003023a002c12f8105096e0cd430192a90d9e0c449f490c9167210ec003802b00be01b441680d880773c9c78d83f308ee3c7c9548e06804b00bc01b80010042097c082800d00260d6c25b833506ca009401d80a10085011e01b8021000208ec02480d5008e15dc01240498002008411d802f006e000c006835b096e0cd401d857706a212e4135807703e9011e0178037001a004c1ad84b7066a0bf4135804382e202dc03c84448077008412f8001020a0d9401b800b06b60cd4043402f8026008412f802f0076010c144804728420c12023c0470042000c01d806b006e0004082835b096e0cd4012857705c60d444ae809108f6009c4ab8053067e154a023c03b00860a8414a8021000601ac017877b006e004c1ad811d04be16dc25b8335046e3104a1086a70256178c0e580250c42152409f892c80870084001801303cd00ee25b8013088900be1ad8021000604740958335096e0d6c00980010042010401b8003001a00bc01d802100060cd425b835b00260004020806b006e1e643cf930926a6082c2ba802523f100ee25b80c4805f00ec01740418016097c00181050d9e0c449f494af046e007400886e10476256c28b857706c900ee9aa8477265500be01d9355215a4c34271802f23fa02447a791a7009208449d0929a805f4d54017839105fe026c95c403b8c064aa436794af2106426c830871d09c6026a01bc01306b60084001811d096e342401d80370082010c0238169096e004c0108003007600dc021804706b6342408e812b261a08542224043808200ec1ad8d09001a010c92b924d07f241d2021c021008200dc1ad8d090006047425b80c5025e08aa020c041006e008400184b70952) (q (ReplayFast.packedGroup 4 0xd6c19a81050362072400a8017002246ec00281fd023a002c00f800f0412073c30e90af103609fc5974011802201549f48019807a080c007401780c205d406184c50045004e00680030002202419a83150336090ca22400d800e000c000880710120d6c25b833500320074009800d08d6118c238830f003604740cf80b3020a4aa41df81b1011e01140e48b07225a036409b828f002e2e6a00ec0210099006e954808f040601ba00cc003000220241ad809f0032131400180011012027c003819f06b612dc00d80c7016604141dd94af0362072401980b08037000423880011012000c00e80e506b6027c301802500364fa2012c0070006056428040198002000c404809f003a039400c806106b6180c00093e90c7a0bdc00d845f024a047200dc007000220041ad84b7066a047411b801b08b210d4118836e80370cbc1f6401980022024403800300c2006c1d88801003200a200dc0011012000c04f835b11e20d6c00180011012027c00384b7003a0394104863d00da031c00d8331160220a4584401d8006000440486cf013d006e00183e108ee1e7c99a401980020d6c25b8335018e01b4235846300b212f2005c00300022024007800300022024400803906b60474403861d03a2429c9a7808d1036118c5af400980020d6c25b804e800f) (ReplayFast.packedGroup 1 0x96e02ac006800700060004404835b066a004c00281930a2a1d740048018800b004c0068003000e000440388011012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40031 : (runProg 6 (evenMask 217) (s40031,get4 s40031 0) p40031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h39 h56 h64 h80 h84 h100 h103 h108 h120 h124 h126 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R u108 Z3088 108) 124),Z6624,(R u1 Z3 1)⟩,⟨Z565,Z4132,Z7371,Z565⟩,⟨Z1353,(R Z5063 u100 100),Z1353,Z1353⟩,⟨(R u108 Z2166 108),Z5964,(R u108 Z2166 108),(R u108 Z2166 108)⟩⟩,⟨⟨(R u65 Z129 65),Z3430,Z6809,(R u65 Z129 65)⟩,⟨Z778,Z4472,Z7506,Z778⟩,⟨(R u93 Z1487 93),Z5230,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z6118,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u39 Z309 39),Z3651,Z7025,(R u39 Z309 39)⟩,⟨(R u84 Z1022 84),Z4740,Z7691,(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5489,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6280,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3878,(R Z7200 u80 80),(R u65 Z441 65)⟩,⟨Z1169,(R Z4896 u126 126),Z1169,Z1169⟩,⟨Z1963,(R (R Z5670 u100 100) u126 126),Z1963,Z1963⟩,⟨(R u56 Z2796 56),Z6454,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3216 64),Z6684,(R u65 Z27 65)⟩,⟨(R u108 Z595 108),(R Z4187 u127 127),(R Z7413 u80 80),(R u108 Z595 108)⟩,⟨Z1375,(R Z5113 u126 126),Z1375,Z1375⟩,⟨(R Z2211 u44 44),Z5998,(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨Z178,Z3472,Z6843,Z178⟩,⟨Z794,Z4532,Z7540,Z794⟩,⟨(R u29 Z1503 29),(R Z5266 u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6158,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z351 u103 103),Z3710,Z7082,(R Z351 u103 103)⟩,⟨(R u84 Z1038 84),(R Z4767 u127 127),Z7724,(R u84 Z1038 84)⟩,⟨(R u39 Z1772 39),(R Z5532 u100 100),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u49 Z2577 49),(R Z6316 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z483,Z3990,Z7257,Z483⟩,⟨Z1200,(R Z4927 u100 100),Z1200,Z1200⟩,⟨(R u39 Z1989 39),Z5719,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2846 56),Z6494,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,Z6748,(R u1 Z44 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4248 u126 126),(R Z7440 u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1413,Z5141,Z1413,Z1413⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6038,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩⟩,⟨⟨Z249,Z3533,Z6871,Z249⟩,⟨(R Z904 u20 20),(R (R Z4587 u100 100) u127 127),Z7618,(R Z904 u20 20)⟩,⟨(R u29 Z1564 29),(R (R Z5312 u126 126) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2466 108),Z6200,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z367,Z3758,Z7124,Z367⟩,⟨Z1106,(R Z4811 u126 126),Z7757,Z1106⟩,⟨Z1837,(R Z5575 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2615 113),Z6358,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z507,(R Z4048 u127 127),(R Z7296 u80 80),Z507⟩,⟨Z1235,(R Z4981 u100 100),Z1235,Z1235⟩,⟨(R u39 Z2035 39),(R (R Z5777 u100 100) u126 126),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2916,Z6538,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3373,Z6775,(R u1 Z91 1)⟩,⟨Z729,Z4380,(R Z7466 u80 80),Z729⟩,⟨(R u84 Z1447 84),(R Z5177 u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2313 109),Z6070,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z286,Z3591,(R Z6944 u80 80),Z286⟩,⟨(R Z959 u20 20),(R Z4691 u127 127),Z7654,(R Z959 u20 20)⟩,⟨(R u64 Z1624 64),Z5449,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2512 113),Z6244,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z389,Z3847,Z7177,Z389⟩,⟨Z1141,(R Z4849 u100 100),Z7803,Z1141⟩,⟨Z1936,(R (R Z5615 u100 100) u126 126),Z1936,Z1936⟩,⟨Z2744,Z6412,Z2744,Z2744⟩⟩,⟨⟨Z536,(R Z4083 u100 100),Z7337,Z536⟩,⟨Z1310,(R Z5015 u100 100),Z1310,Z1310⟩,⟨Z2083,Z5886,Z2083,Z2083⟩,⟨Z3015,Z6582,Z3015,Z3015⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 (R u108 Z3098 108) 124),Z6660,(R u1 Z9 1)⟩,⟨Z570,Z4148,Z7375,Z570⟩,⟨Z1357,(R Z5071 u126 126),Z1357,Z1357⟩,⟨(R u108 Z2176 108),(R Z5972 u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩⟩,⟨⟨Z146,Z3454,Z6821,Z146⟩,⟨Z782,Z4487,Z7513,Z782⟩,⟨(R u93 Z1491 93),(R Z5237 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),Z6126,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z321,Z3672,Z7039,Z321⟩,⟨(R u84 Z1026 84),(R Z4749 u126 126),Z7699,(R u84 Z1026 84)⟩,⟨Z1734,(R Z5501 u126 126),Z1734,Z1734⟩,⟨(R u113 Z2549 113),Z6288,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z455,Z3882,Z7230,Z455⟩,⟨Z1180,Z4906,Z1180,Z1180⟩,⟨Z1969,(R Z5691 u126 126),Z1969,Z1969⟩,⟨(R u39 Z2807 39),Z6462,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3268 64),Z6696,(R u65 Z31 65)⟩,⟨(R u108 Z606 108),Z4200,(R Z7424 u80 80),(R u108 Z606 108)⟩,⟨Z1392,Z5118,Z1392,Z1392⟩,⟨(R u108 Z2219 108),Z6010,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨(R Z189 u100 100),Z3493,Z6850,(R Z189 u100 100)⟩,⟨Z798,(R Z4550 u127 127),Z7544,Z798⟩,⟨(R u29 Z1507 29),(R Z5272 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),Z6172,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z355,Z3718,Z7086,Z355⟩,⟨(R u29 Z1044 29),Z4773,Z7736,(R u29 Z1044 29)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5537,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2587 49),(R Z6328 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z489,Z3996,Z7263,Z489⟩,⟨(R u56 Z1210 56),Z4953,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u39 Z1995 39),(R Z5736 u126 126),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u56 Z2850 56),Z6502,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,Z6755,(R u65 Z64 65)⟩,⟨Z686,Z4314,(R Z7447 u80 80),Z686⟩,⟨Z1425,(R Z5147 u127 127),Z1425,Z1425⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6046,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨Z262,Z3542,Z6876,Z262⟩,⟨(R u84 Z920 84),(R Z4615 u126 126),Z7633,(R u84 Z920 84)⟩,⟨(R u29 Z1568 29),Z5422,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2492 49),Z6212,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z371,Z3767,Z7139,Z371⟩,⟨Z1112,Z4821,Z7770,Z1112⟩,⟨Z1871,(R (R Z5586 u126 126) u127 127),Z1871,Z1871⟩,⟨Z2628,Z6369,Z2628,Z2628⟩⟩,⟨⟨Z511,Z4055,(R Z7301 u80 80),Z511⟩,⟨(R u84 Z1244 84),(R Z4990 u127 127),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u39 Z2039 39),(R (R (R Z5788 u100 100) u126 126) u127 127),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2939 113),Z6550,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3382,(R Z6782 u80 80),(R u1 Z101 1)⟩,⟨Z745,(R Z4384 u100 100),(R Z7479 u80 80),Z745⟩,⟨(R u124 Z1452 124),(R Z5185 u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2318 109),Z6084,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z290,Z3613,Z6974,Z290⟩,⟨(R u84 Z969 84),(R Z4704 u126 126),Z7661,(R u84 Z969 84)⟩,⟨(R Z1653 u80 80),(R Z5462 u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2516 113),Z6252,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z398,Z3854,Z7182,Z398⟩,⟨Z1145,(R Z4857 u126 126),Z7808,Z1145⟩,⟨Z1943,Z5632,Z1943,Z1943⟩,⟨Z2754,Z6420,Z2754,Z2754⟩⟩,⟨⟨Z545,Z4088,Z7345,Z545⟩,⟨Z1319,(R Z5027 u126 126),Z1319,Z1319⟩,⟨(R u109 Z2128 109),Z5907,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3022 u60 60),Z6590,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 (R u29 Z3121 29) 45),Z6668,(R u65 Z19 65)⟩,⟨Z577,Z4156,Z7388,Z577⟩,⟨Z1362,(R Z5092 u100 100),Z1362,Z1362⟩,⟨Z2182,Z5982,Z2182,Z2182⟩⟩,⟨⟨Z163,Z3460,Z6829,Z163⟩,⟨Z786,(R Z4510 u127 127),Z7525,Z786⟩,⟨(R u93 Z1495 93),Z5253,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),Z6134,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z332,Z3679,(R Z7068 u80 80),Z332⟩,⟨(R u84 Z1030 84),Z4754,Z7706,(R u84 Z1030 84)⟩,⟨Z1756,Z5514,Z1756,Z1756⟩,⟨(R u113 Z2553 113),(R Z6302 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z466,Z3974,Z7239,Z466⟩,⟨Z1192,Z4916,Z1192,Z1192⟩,⟨Z1974,(R Z5701 u127 127),Z1974,Z1974⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6474,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 (R u56 Z3279 56) 64),Z6720,(R u1 Z36 1)⟩,⟨Z618,Z4212,(R Z7429 u80 80),Z618⟩,⟨Z1405,(R Z5125 u126 126),Z1405,Z1405⟩,⟨(R u108 Z2224 108),Z6018,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨(R u1 Z206 1),Z3500,Z6854,(R u1 Z206 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4556 u100 100),Z7557,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),(R Z5283 u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),Z6180,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z359,Z3724,Z7092,Z359⟩,⟨(R u93 Z1076 93),(R Z4783 u127 127),Z7742,(R u93 Z1076 93)⟩,⟨Z1821,(R Z5546 u100 100),Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R Z6336 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z497,(R Z4012 u100 100),Z7270,Z497⟩,⟨(R u56 Z1217 56),(R Z4964 u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u39 Z2000 39),(R Z5745 u126 126),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6514,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3353,(R Z6764 u80 80),(R u65 Z68 65)⟩,⟨Z696,(R Z4330 u100 100),(R Z7453 u80 80),Z696⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5155 u100 100) u126 126),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6054,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z269,Z3550,(R Z6902 u80 80),Z269⟩,⟨(R u84 Z924 84),Z4651,Z7639,(R u84 Z924 84)⟩,⟨(R u93 Z1582 93),(R Z5430 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),Z6220,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z377,Z3797,Z7148,Z377⟩,⟨Z1119,Z4827,Z7774,Z1119⟩,⟨(R u109 Z1905 109),(R Z5598 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6378,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z522,Z4065,Z7308,Z522⟩,⟨(R u93 Z1281 93),(R Z5001 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2045,(R Z5845 u126 126),Z2045,Z2045⟩,⟨Z2965,Z6558,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3395,(R Z6787 u80 80),(R u65 Z115 65)⟩,⟨Z750,(R Z4418 u127 127),(R Z7486 u80 80),Z750⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5211,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2322 109),Z6096,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z294,Z3633,Z6996,Z294⟩,⟨Z979,(R (R Z4731 u126 126) u127 127),Z7673,Z979⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5468 u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2521 113),Z6260,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3861,(R Z7191 u80 80),(R Z403 u80 80)⟩,⟨Z1149,(R Z4862 u100 100),Z7835,Z1149⟩,⟨Z1949,(R Z5645 u126 126),Z1949,Z1949⟩,⟨(R (R Z2782 u120 120) u126 126),Z6432,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z555,(R Z4114 u126 126),Z7356,Z555⟩,⟨Z1327,(R Z5041 u127 127),Z1327,Z1327⟩,⟨Z2145,Z5939,Z2145,Z2145⟩,⟨(R u124 Z3034 124),Z6606,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 (R u93 Z3151 93) 109),Z6680,(R u65 Z23 65)⟩,⟨(R Z588 u44 44),Z4168,(R Z7403 u80 80),(R Z588 u44 44)⟩,⟨Z1368,(R Z5101 u127 127),Z1368,Z1368⟩,⟨Z2206,Z5990,Z2206,Z2206⟩⟩,⟨⟨(R Z167 u20 20),Z3465,Z6834,(R Z167 u20 20)⟩,⟨Z790,Z4520,Z7534,Z790⟩,⟨(R u93 Z1499 93),Z5259,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z6148,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z347,Z3684,(R Z7073 u80 80),Z347⟩,⟨(R u84 Z1034 84),(R Z4758 u100 100),Z7710,(R u84 Z1034 84)⟩,⟨(R Z1762 u100 100),Z5523,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2557 113),(R Z6308 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z475,Z3980,Z7248,Z475⟩,⟨Z1196,Z4923,Z1196,Z1196⟩,⟨(R u39 Z1982 39),(R Z5712 u100 100),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6482,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,Z6734,(R u1 Z40 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4227,(R Z7435 u80 80),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1409,Z5133,Z1409,Z1409⟩,⟨Z2232,Z6030,Z2232,Z2232⟩⟩,⟨⟨(R u65 Z232 65),Z3506,Z6860,(R u65 Z232 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4568 u100 100),Z7601,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R Z5301 u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2444,Z6192,Z2444,Z2444⟩⟩,⟨⟨Z363,Z3738,Z7112,Z363⟩,⟨Z1095,Z4802,Z7746,Z1095⟩,⟨Z1828,(R Z5557 u126 126),Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R Z6344 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z503,(R Z4042 u126 126),Z7283,Z503⟩,⟨Z1229,(R Z4977 u126 126),Z1229,Z1229⟩,⟨(R u39 Z2031 39),(R (R Z5759 u100 100) u126 126),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6524,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨Z87,Z3366,Z6770,Z87⟩,⟨(R Z720 u80 80),(R Z4362 u126 126),(R Z7459 u80 80),(R Z720 u80 80)⟩,⟨(R u124 Z1443 124),(R Z5164 u127 127),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2303 45),Z6062,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z276,Z3582,(R Z6936 u80 80),Z276⟩,⟨Z936,(R Z4671 u127 127),Z7647,Z936⟩,⟨Z1606,Z5438,Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R Z6236 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z382,Z3830,Z7161,Z382⟩,⟨Z1135,Z4838,Z7785,Z1135⟩,⟨Z1925,(R Z5608 u100 100),Z1925,Z1925⟩,⟨(R u113 Z2713 113),Z6402,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z531,Z4075,Z7323,Z531⟩,⟨(R u93 Z1293 93),Z5007,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2071,(R (R Z5862 u126 126) u127 127),Z2071,Z2071⟩,⟨(R u124 Z2987 124),Z6570,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3417,(R Z6791 u80 80),(R u65 Z125 65)⟩,⟨(R Z772 u80 80),(R Z4431 u100 100),Z7501,(R Z772 u80 80)⟩,⟨(R u29 Z1483 29),(R Z5220 u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),(R Z6110 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z298,Z3641,Z7011,Z298⟩,⟨(R u84 Z1018 84),Z4736,Z7678,(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5475,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6272,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3874,(R Z7196 u80 80),(R u1 Z408 1)⟩,⟨Z1158,(R Z4874 u126 126),Z7844,Z1158⟩,⟨Z1957,Z5654,Z1957,Z1957⟩,⟨(R (R Z2786 u120 120) u126 126),Z6442,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z561,(R Z4120 u127 127),Z7364,Z561⟩,⟨Z1347,(R Z5050 u127 127),Z1347,Z1347⟩,⟨(R Z2158 u44 44),Z5956,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6616,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 (R u108 Z3092 108) 124),Z6654,(R u1 Z5 1)⟩,⟨Z566,Z4134,Z7372,Z566⟩,⟨Z1354,Z5064,Z1354,Z1354⟩,⟨Z2171,Z5966,Z2171,Z2171⟩⟩,⟨⟨(R u65 Z130 65),Z3434,Z6814,(R u65 Z130 65)⟩,⟨Z779,(R Z4474 u100 100),Z7507,Z779⟩,⟨(R u93 Z1488 93),(R Z5233 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z6120,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u39 Z310 39),Z3652,Z7027,(R u39 Z310 39)⟩,⟨(R u84 Z1023 84),(R Z4741 u100 100),Z7692,(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5492 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6282,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3879,Z7203,(R u65 Z446 65)⟩,⟨Z1170,(R Z4897 u127 127),Z1170,Z1170⟩,⟨Z1966,(R (R Z5671 u100 100) u127 127),Z1966,Z1966⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6456,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3237,Z6690,(R u65 Z28 65)⟩,⟨(R u108 Z600 108),(R Z4188 u127 127),(R Z7414 u80 80),(R u108 Z600 108)⟩,⟨Z1377,(R Z5114 u127 127),Z1377,Z1377⟩,⟨(R Z2212 u44 44),Z6000,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨(R u84 Z179 84),Z3488,Z6845,(R u84 Z179 84)⟩,⟨Z795,(R Z4546 u126 126),Z7541,Z795⟩,⟨(R u29 Z1504 29),(R Z5267 u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2385 45),Z6162,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3712,Z7083,(R Z352 u103 103)⟩,⟨(R u84 Z1039 84),Z4769,Z7725,(R u84 Z1039 84)⟩,⟨Z1789,Z5533,Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R Z6318 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z484,Z3991,Z7259,Z484⟩,⟨Z1201,Z4932,Z1201,Z1201⟩,⟨(R u39 Z1990 39),(R Z5723 u126 126),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2847 56),Z6496,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,(R Z6749 u80 80),(R u1 Z45 1)⟩,⟨Z671,(R Z4250 u127 127),(R Z7442 u80 80),Z671⟩,⟨Z1414,Z5142,Z1414,Z1414⟩,⟨(R u108 Z2272 108),Z6040,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨Z251,Z3536,Z6872,Z251⟩,⟨(R Z906 u20 20),(R (R Z4588 u100 100) u127 127),Z7621,(R Z906 u20 20)⟩,⟨(R u29 Z1565 29),Z5419,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2472 108),Z6202,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z368,Z3759,Z7131,Z368⟩,⟨Z1107,Z4815,Z7759,Z1107⟩,⟨(R Z1840 u44 44),(R Z5576 u127 127),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2616 113),Z6362,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z508,Z4050,(R Z7297 u80 80),Z508⟩,⟨(R u84 Z1238 84),Z4985,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z5778 u100 100) u127 127),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2921 113),Z6540,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3375,Z6777,(R u1 Z92 1)⟩,⟨Z730,(R Z4381 u100 100),(R Z7474 u80 80),Z730⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5178,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2315 109),Z6078,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z287,Z3594,Z6947,Z287⟩,⟨(R Z960 u20 20),(R Z4692 u127 127),Z7655,(R Z960 u20 20)⟩,⟨(R u64 Z1625 64),(R Z5454 u100 100),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2513 113),Z6246,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z391,Z3849,Z7178,Z391⟩,⟨Z1142,Z4850,Z7804,Z1142⟩,⟨Z1937,(R (R Z5616 u100 100) u127 127),Z1937,Z1937⟩,⟨(R u56 Z2748 56),Z6414,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z537,(R Z4084 u100 100),Z7339,Z537⟩,⟨Z1315,(R Z5016 u100 100),Z1315,Z1315⟩,⟨(R u45 Z2084 45),(R Z5894 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3018,Z6584,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R u124 Z3100 124) u128 128),Z6662,(R u1 Z10 1)⟩,⟨Z571,(R Z4151 u100 100),Z7383,Z571⟩,⟨Z1358,(R Z5072 u127 127),Z1358,Z1358⟩,⟨(R u108 Z2177 108),Z5974,(R u108 Z2177 108),(R u108 Z2177 108)⟩⟩,⟨⟨Z148,Z3455,Z6823,Z148⟩,⟨Z783,Z4492,Z7514,Z783⟩,⟨(R u93 Z1492 93),Z5247,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z6128,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z328,Z3674,(R Z7053 u80 80),Z328⟩,⟨(R u84 Z1027 84),(R Z4750 u127 127),Z7700,(R u84 Z1027 84)⟩,⟨Z1735,(R Z5502 u127 127),Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R Z6294 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z459,Z3883,Z7232,Z459⟩,⟨Z1181,Z4908,Z1181,Z1181⟩,⟨Z1971,(R Z5696 u126 126),Z1971,Z1971⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6464,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R u56 Z3272 56) 64),Z6704,(R u65 Z32 65)⟩,⟨(R u108 Z607 108),Z4203,(R Z7425 u80 80),(R u108 Z607 108)⟩,⟨Z1394,Z5120,Z1394,Z1394⟩,⟨(R u108 Z2220 108),Z6012,(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨Z194,Z3495,Z6851,Z194⟩,⟨Z799,(R Z4551 u127 127),Z7552,Z799⟩,⟨(R u29 Z1508 29),(R (R Z5275 u100 100) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),(R Z6174 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z356,Z3719,Z7087,Z356⟩,⟨(R u29 Z1056 29),(R Z4774 u100 100),Z7737,(R u29 Z1056 29)⟩,⟨(R Z1815 u100 100),(R Z5540 u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2588 49),(R Z6330 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z491,Z3998,Z7266,Z491⟩,⟨(R u56 Z1211 56),(R Z4956 u100 100),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u39 Z1996 39),(R Z5737 u127 127),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6504,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,Z6756,(R u65 Z65 65)⟩,⟨Z692,Z4316,(R Z7448 u80 80),Z692⟩,⟨(R Z1434 u20 20),(R Z5148 u100 100),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6048,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨Z263,Z3543,Z6878,Z263⟩,⟨(R u84 Z921 84),(R Z4616 u126 126),Z7634,(R u84 Z921 84)⟩,⟨(R u29 Z1569 29),Z5424,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2493 49),Z6214,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z372,Z3774,Z7140,Z372⟩,⟨Z1114,(R Z4824 u126 126),Z7771,Z1114⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5592,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2634 56),Z6370,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z512,Z4056,(R Z7302 u80 80),Z512⟩,⟨(R Z1251 u120 120),Z4991,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z5806 u127 127),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z2942,Z6552,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3385,(R Z6783 u80 80),(R u1 Z102 1)⟩,⟨Z746,Z4388,(R Z7480 u80 80),Z746⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5186 u127 127),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2319 109),Z6086,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z291,Z3614,Z6976,Z291⟩,⟨(R u84 Z970 84),(R Z4707 u127 127),Z7662,(R u84 Z970 84)⟩,⟨(R Z1654 u128 128),(R Z5463 u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2517 113),Z6254,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3855,Z7183,(R Z400 u80 80)⟩,⟨Z1146,(R Z4858 u127 127),Z7810,Z1146⟩,⟨Z1945,Z5633,Z1945,Z1945⟩,⟨Z2770,Z6426,Z2770,Z2770⟩⟩,⟨⟨Z550,Z4094,Z7349,Z550⟩,⟨Z1321,(R Z5028 u127 127),Z1321,Z1321⟩,⟨Z2133,Z5915,Z2133,Z2133⟩,⟨(R Z3023 u60 60),Z6592,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 (R u29 Z3124 29) 45),Z6674,(R u65 Z20 65)⟩,⟨Z579,Z4163,Z7390,Z579⟩,⟨Z1364,Z5093,Z1364,Z1364⟩,⟨Z2187,Z5984,Z2187,Z2187⟩⟩,⟨⟨(R Z164 u20 20),Z3462,Z6830,(R Z164 u20 20)⟩,⟨Z787,(R Z4511 u127 127),Z7526,Z787⟩,⟨(R u93 Z1496 93),(R Z5256 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z6138,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z334,Z3680,(R Z7069 u80 80),Z334⟩,⟨(R u84 Z1031 84),Z4755,Z7707,(R u84 Z1031 84)⟩,⟨(R Z1759 u100 100),(R Z5520 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2554 113),(R Z6304 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z469,Z3976,Z7240,Z469⟩,⟨Z1193,(R Z4919 u126 126),Z1193,Z1193⟩,⟨Z1975,(R (R Z5707 u126 126) u127 127),Z1975,Z1975⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6476,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 (R u56 Z3284 56) 64),Z6723,(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4215 u100 100),(R Z7430 u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1406,Z5127,Z1406,Z1406⟩,⟨(R u108 Z2225 108),Z6020,(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨Z218,Z3501,Z6857,Z218⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4562 u100 100),Z7559,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),(R Z5284 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),Z6184,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z360,Z3733,Z7102,Z360⟩,⟨(R u93 Z1077 93),Z4799,Z7743,(R u93 Z1077 93)⟩,⟨Z1822,(R (R Z5549 u100 100) u126 126),Z1822,Z1822⟩,⟨(R u113 Z2602 113),(R Z6341 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z498,Z4022,Z7278,Z498⟩,⟨(R u56 Z1221 56),(R Z4965 u127 127),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u39 Z2001 39),(R Z5746 u127 127),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6516,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3355,Z6766,(R u65 Z69 65)⟩,⟨Z714,(R Z4332 u100 100),(R Z7455 u80 80),Z714⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5156 u100 100) u127 127),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6056,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩⟩,⟨⟨Z270,Z3572,Z6909,Z270⟩,⟨(R u84 Z925 84),(R Z4667 u126 126),Z7643,(R u84 Z925 84)⟩,⟨(R u93 Z1590 93),(R Z5433 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z6224,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z378,Z3799,Z7150,Z378⟩,⟨Z1127,(R Z4828 u100 100),Z7782,Z1127⟩,⟨(R u109 Z1906 109),Z5601,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,Z6382,Z2681,Z2681⟩⟩,⟨⟨Z524,Z4066,Z7310,Z524⟩,⟨(R u93 Z1286 93),(R Z5002 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2046 56),(R Z5846 u127 127),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z2967 u60 60),Z6560,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3397,(R Z6788 u80 80),(R u65 Z116 65)⟩,⟨Z767,(R Z4420 u127 127),Z7489,Z767⟩,⟨(R u124 Z1458 124),(R Z5212 u100 100),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2323 109),Z6102,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z295,Z3635,Z7001,Z295⟩,⟨Z988,(R (R Z4732 u126 126) u127 127),Z7674,Z988⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5471 u100 100) u126 126),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2522,Z6262,Z2522,Z2522⟩⟩,⟨⟨(R Z404 u80 80),Z3866,(R Z7192 u80 80),(R Z404 u80 80)⟩,⟨Z1153,(R Z4863 u100 100),Z7837,Z1153⟩,⟨Z1951,(R Z5646 u127 127),Z1951,Z1951⟩,⟨(R Z2783 u120 120),Z6434,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z557,(R Z4116 u126 126),Z7357,Z557⟩,⟨Z1336,(R Z5045 u126 126),Z1336,Z1336⟩,⟨Z2154,Z5942,Z2154,Z2154⟩,⟨(R u124 Z3035 124),Z6608,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3169 64),Z6681,(R u65 Z24 65)⟩,⟨(R Z590 u44 44),(R Z4182 u126 126),(R Z7406 u80 80),(R Z590 u44 44)⟩,⟨Z1369,Z5104,Z1369,Z1369⟩,⟨Z2207,Z5992,Z2207,Z2207⟩⟩,⟨⟨Z172,Z3467,Z6835,Z172⟩,⟨Z791,Z4527,Z7535,Z791⟩,⟨Z1500,Z5261,Z1500,Z1500⟩,⟨(R u109 Z2364 109),Z6150,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z348 u103 103),Z3688,(R Z7074 u80 80),(R Z348 u103 103)⟩,⟨(R u84 Z1035 84),Z4761,Z7718,(R u84 Z1035 84)⟩,⟨Z1763,Z5527,Z1763,Z1763⟩,⟨(R u113 Z2558 113),(R Z6310 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z478,Z3982,Z7249,Z478⟩,⟨Z1197,Z4924,Z1197,Z1197⟩,⟨(R u39 Z1983 39),(R (R Z5715 u100 100) u126 126),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2843 56),Z6484,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3320,Z6736,(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4231,(R Z7436 u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1410,(R Z5137 u127 127),Z1410,Z1410⟩,⟨Z2235,Z6032,Z2235,Z2235⟩⟩,⟨⟨(R u65 Z233 65),Z3527,Z6861,(R u65 Z233 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4582 u100 100) u126 126),Z7603,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5302 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2450,Z6194,Z2450,Z2450⟩⟩,⟨⟨Z364,Z3739,Z7113,Z364⟩,⟨Z1096,(R Z4803 u100 100),Z7754,Z1096⟩,⟨Z1830,(R Z5558 u127 127),Z1830,Z1830⟩,⟨(R u113 Z2612 113),Z6350,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z504,(R Z4043 u126 126),Z7285,Z504⟩,⟨Z1230,(R Z4978 u127 127),Z1230,Z1230⟩,⟨(R u39 Z2032 39),(R (R Z5760 u100 100) u127 127),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 Z2859 56),Z6528,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨Z88,Z3368,Z6771,Z88⟩,⟨(R Z721 u80 80),(R Z4364 u126 126),(R Z7462 u80 80),(R Z721 u80 80)⟩,⟨(R u84 Z1444 84),Z5172,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2304 45),Z6064,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z282,Z3585,(R Z6938 u80 80),Z282⟩,⟨Z954,(R Z4672 u127 127),Z7648,Z954⟩,⟨Z1612,(R Z5441 u126 126),Z1612,Z1612⟩,⟨(R u113 Z2509 113),Z6238,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z383,Z3837,Z7163,Z383⟩,⟨Z1137,(R Z4839 u100 100),Z7787,Z1137⟩,⟨Z1928,(R Z5610 u100 100),Z1928,Z1928⟩,⟨(R u113 Z2719 113),Z6404,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z533,Z4079,Z7333,Z533⟩,⟨(R u93 Z1299 93),(R Z5010 u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R Z5868 u126 126) u127 127),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z2988 124),Z6572,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3422,Z6794,(R u65 Z126 65)⟩,⟨(R Z773 u80 80),(R Z4432 u100 100),Z7502,(R Z773 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5221 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z6113,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z299,Z3642,Z7014,Z299⟩,⟨(R u84 Z1019 84),Z4737,Z7680,(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5476,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z6274,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z429,Z3875,(R Z7197 u80 80),Z429⟩,⟨Z1160,(R Z4875 u127 127),Z7846,Z1160⟩,⟨Z1960,Z5656,Z1960,Z1960⟩,⟨Z2787,Z6444,Z2787,Z2787⟩⟩,⟨⟨Z562,Z4123,Z7365,Z562⟩,⟨Z1348,(R (R Z5056 u126 126) u127 127),Z1348,Z1348⟩,⟨(R Z2159 u44 44),Z5958,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3082 124),Z6618,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z3093 124),Z6656,(R u1 Z6 1)⟩,⟨Z567,Z4136,Z7373,Z567⟩,⟨Z1355,Z5067,Z1355,Z1355⟩,⟨(R u108 Z2173 108),Z5968,(R u108 Z2173 108),(R u108 Z2173 108)⟩⟩,⟨⟨Z139,Z3451,Z6819,Z139⟩,⟨Z780,(R Z4475 u100 100),Z7509,Z780⟩,⟨(R u93 Z1489 93),(R Z5234 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z6122,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z314,Z3656,Z7029,Z314⟩,⟨(R u84 Z1024 84),Z4744,Z7695,(R u84 Z1024 84)⟩,⟨Z1712,(R Z5497 u126 126),Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6284,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3880,Z7206,(R u65 Z447 65)⟩,⟨Z1172,(R (R Z4903 u126 126) u127 127),Z1172,Z1172⟩,⟨Z1967,Z5674,Z1967,Z1967⟩,⟨(R u39 Z2801 39),Z6458,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 (R u56 Z3266 56) 64),Z6692,(R u65 Z29 65)⟩,⟨(R u108 Z601 108),Z4194,(R Z7419 u80 80),(R u108 Z601 108)⟩,⟨Z1380,Z5116,Z1380,Z1380⟩,⟨(R u108 Z2217 108),Z6006,(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨(R u84 Z181 84),Z3489,Z6846,(R u84 Z181 84)⟩,⟨Z796,(R Z4547 u126 126),Z7542,Z796⟩,⟨(R u29 Z1505 29),(R Z5270 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z6164,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z353,Z3715,Z7084,Z353⟩,⟨(R u84 Z1040 84),Z4770,Z7727,(R u84 Z1040 84)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5535,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2579 49),(R Z6320 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z485,Z3992,Z7260,Z485⟩,⟨Z1204,(R Z4935 u126 126),Z1204,Z1204⟩,⟨(R u39 Z1993 39),(R Z5724 u127 127),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6498,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3333,Z6753,(R u65 Z62 65)⟩,⟨Z682,(R Z4251 u127 127),(R Z7444 u80 80),Z682⟩,⟨Z1416,Z5143,Z1416,Z1416⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6042 u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩⟩,⟨⟨Z255,Z3538,Z6874,Z255⟩,⟨(R Z907 u20 20),Z4596,Z7623,(R Z907 u20 20)⟩,⟨(R u29 Z1566 29),Z5420,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6204,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z369,Z3763,Z7132,Z369⟩,⟨Z1108,(R Z4816 u100 100),Z7760,Z1108⟩,⟨(R Z1842 u44 44),(R Z5579 u126 126),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2617 113),Z6366,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z509,Z4051,(R Z7298 u80 80),Z509⟩,⟨(R u84 Z1239 84),Z4986,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u39 Z2037 39),(R (R Z5781 u100 100) u126 126),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2927 113),Z6546,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3376,(R Z6779 u80 80),(R u1 Z99 1)⟩,⟨Z732,(R Z4382 u100 100),(R Z7475 u80 80),Z732⟩,⟨(R u84 Z1450 84),(R Z5181 u126 126),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2316 109),Z6080,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z288,Z3595,Z6950,Z288⟩,⟨(R u84 Z967 84),(R Z4702 u126 126),Z7656,(R u84 Z967 84)⟩,⟨(R u64 Z1626 64),Z5455,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2514 113),Z6248,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z392,Z3850,Z7179,Z392⟩,⟨Z1143,Z4852,Z7805,Z1143⟩,⟨Z1940,Z5618,Z1940,Z1940⟩,⟨(R u56 Z2749 56),Z6416,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z541,Z4086,Z7343,Z541⟩,⟨Z1316,(R (R Z5019 u100 100) u126 126),Z1316,Z1316⟩,⟨(R u45 Z2095 45),Z5899,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z3020 u60 60),Z6586,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3105,Z6664,(R u1 Z11 1)⟩,⟨Z573,(R Z4152 u100 100),Z7384,Z573⟩,⟨Z1359,Z5089,Z1359,Z1359⟩,⟨(R u108 Z2178 108),Z5978,(R u108 Z2178 108),(R u108 Z2178 108)⟩⟩,⟨⟨Z159,Z3456,Z6824,Z159⟩,⟨Z784,(R Z4507 u126 126),Z7522,Z784⟩,⟨(R u93 Z1493 93),(R Z5248 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z6130,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z329,Z3675,Z7054,Z329⟩,⟨(R u84 Z1028 84),Z4751,Z7701,(R u84 Z1028 84)⟩,⟨Z1736,(R (R Z5508 u126 126) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2551 113),(R Z6298 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z460,Z3885,Z7233,Z460⟩,⟨Z1182,Z4910,Z1182,Z1182⟩,⟨Z1972,(R Z5697 u127 127),Z1972,Z1972⟩,⟨(R (R Z2835 u120 120) u127 127),Z6470,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u56 Z3273 56) 64),(R Z6716 u80 80),(R u65 Z34 65)⟩,⟨(R u108 Z611 108),Z4207,(R Z7426 u80 80),(R u108 Z611 108)⟩,⟨Z1396,Z5121,Z1396,Z1396⟩,⟨(R u108 Z2222 108),Z6014,(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3496,Z6852,(R u1 Z195 1)⟩,⟨Z801,(R Z4552 u127 127),Z7553,Z801⟩,⟨(R u29 Z1509 29),(R (R Z5276 u100 100) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6176 u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z357,Z3721,Z7089,Z357⟩,⟨(R u29 Z1062 29),Z4779,Z7738,(R u29 Z1062 29)⟩,⟨(R Z1817 u103 103),(R Z5541 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),(R Z6332 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z492,Z4008,Z7267,Z492⟩,⟨Z1215,Z4957,Z1215,Z1215⟩,⟨(R u39 Z1998 39),(R Z5741 u126 126),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2852 56),Z6510,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,Z6758,(R u65 Z66 65)⟩,⟨Z694,Z4318,(R Z7449 u80 80),Z694⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5150 u100 100),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u108 Z2281 108),Z6050,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z267,Z3546,(R Z6886 u80 80),Z267⟩,⟨(R u84 Z922 84),(R Z4619 u127 127),Z7635,(R u84 Z922 84)⟩,⟨(R u93 Z1580 93),Z5426,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),Z6216,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z373,Z3793,Z7143,Z373⟩,⟨Z1116,(R Z4825 u127 127),Z7772,Z1116⟩,⟨(R u45 Z1880 45),(R Z5596 u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6371,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z518,Z4062,(R Z7303 u80 80),Z518⟩,⟨Z1254,(R Z4992 u100 100),Z1254,Z1254⟩,⟨(R u56 Z2042 56),(R Z5810 u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2946,Z6554,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3392,(R Z6784 u80 80),(R u1 Z103 1)⟩,⟨Z747,Z4404,(R Z7481 u80 80),Z747⟩,⟨(R u124 Z1455 124),(R (R Z5192 u126 126) u127 127),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2320 109),Z6092,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z292,Z3620,Z6978,Z292⟩,⟨(R u84 Z971 84),(R Z4708 u127 127),Z7663,(R u84 Z971 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5464 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),Z6256,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3856,Z7184,(R Z401 u80 80)⟩,⟨Z1147,(R Z4859 u100 100),Z7815,Z1147⟩,⟨Z1946,(R Z5636 u126 126),Z1946,Z1946⟩,⟨Z2779,Z6428,Z2779,Z2779⟩⟩,⟨⟨Z551,Z4095,Z7353,Z551⟩,⟨Z1322,Z5037,Z1322,Z1322⟩,⟨Z2136,Z5923,Z2136,Z2136⟩,⟨(R Z3024 u60 60),Z6594,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 (R u29 Z3125 29) 45),Z6676,(R u65 Z21 65)⟩,⟨Z582,Z4164,(R Z7399 u80 80),Z582⟩,⟨Z1365,Z5097,Z1365,Z1365⟩,⟨Z2189,Z5986,Z2189,Z2189⟩⟩,⟨⟨(R Z165 u20 20),Z3463,Z6831,(R Z165 u20 20)⟩,⟨Z788,(R Z4512 u127 127),Z7531,Z788⟩,⟨(R u93 Z1497 93),(R Z5257 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z6140,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z340,Z3682,(R Z7070 u80 80),Z340⟩,⟨(R u84 Z1032 84),Z4756,Z7708,(R u84 Z1032 84)⟩,⟨(R Z1760 u100 100),Z5521,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2555 113),(R Z6306 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z471,Z3978,Z7243,Z471⟩,⟨Z1194,(R Z4920 u127 127),Z1194,Z1194⟩,⟨Z1976,(R Z5708 u100 100),Z1976,Z1976⟩,⟨(R (R Z2839 u103 103) u127 127),Z6478,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,Z6725,(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4219,(R Z7432 u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1407,Z5131,Z1407,Z1407⟩,⟨Z2229,Z6022,Z2229,Z2229⟩⟩,⟨⟨(R u65 Z221 65),Z3503,Z6858,(R u65 Z221 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4564 u100 100),Z7592,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),(R Z5296 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2421 109),Z6186,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z361,Z3735,Z7108,Z361⟩,⟨(R u93 Z1082 93),Z4800,Z7744,(R u93 Z1082 93)⟩,⟨Z1824,(R (R Z5550 u100 100) u127 127),Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z6342 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z500,Z4026,Z7279,Z500⟩,⟨(R Z1222 u20 20),Z4968,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u39 Z2002 39),(R (R Z5752 u126 126) u127 127),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u56 Z2856 56),Z6518,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3357,Z6768,(R u65 Z70 65)⟩,⟨(R Z718 u80 80),Z4334,(R Z7456 u80 80),(R Z718 u80 80)⟩,⟨Z1440,Z5158,Z1440,Z1440⟩,⟨(R u45 Z2297 45),Z6058,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z273,Z3578,(R Z6932 u80 80),Z273⟩,⟨Z926,(R Z4668 u126 126),Z7644,Z926⟩,⟨(R u93 Z1591 93),Z5434,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z6228,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z379,Z3800,Z7158,Z379⟩,⟨Z1133,Z4829,Z7783,Z1133⟩,⟨(R Z1920 u103 103),(R Z5606 u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),Z6384,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z525,Z4070,Z7311,Z525⟩,⟨(R u93 Z1287 93),Z5005,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,(R (R Z5852 u126 126) u127 127),Z2048,Z2048⟩,⟨(R Z2970 u60 60),Z6562,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3410,(R Z6789 u80 80),(R u65 Z117 65)⟩,⟨Z768,Z4427,Z7492,Z768⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5213,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2324 109),Z6104,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z296,Z3637,Z7004,Z296⟩,⟨(R u84 Z1016 84),Z4733,Z7675,(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5472 u100 100) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z6264,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3868,(R Z7193 u80 80),(R Z405 u80 80)⟩,⟨Z1154,(R (R Z4866 u100 100) u126 126),Z7838,Z1154⟩,⟨Z1953,(R (R Z5652 u126 126) u127 127),Z1953,Z1953⟩,⟨(R (R Z2784 u120 120) u126 126),Z6436,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z559,(R Z4118 u127 127),Z7360,Z559⟩,⟨Z1341,(R Z5046 u127 127),Z1341,Z1341⟩,⟨Z2156,Z5947,Z2156,Z2156⟩,⟨(R Z3051 u127 127),Z6610,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3170 64),Z6682,(R u65 Z25 65)⟩,⟨Z593,(R Z4183 u126 126),(R Z7409 u80 80),Z593⟩,⟨Z1370,Z5108,Z1370,Z1370⟩,⟨Z2209,Z5994,Z2209,Z2209⟩⟩,⟨⟨(R u84 Z173 84),Z3469,Z6839,(R u84 Z173 84)⟩,⟨Z792,Z4528,Z7536,Z792⟩,⟨(R u29 Z1501 29),Z5262,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z6154,Z2382,Z2382⟩⟩,⟨⟨(R Z349 u103 103),Z3707,(R Z7078 u80 80),(R Z349 u103 103)⟩,⟨(R u84 Z1036 84),Z4763,Z7721,(R u84 Z1036 84)⟩,⟨Z1765,(R Z5530 u126 126),Z1765,Z1765⟩,⟨Z2575,(R Z6312 u80 80),Z2575,Z2575⟩⟩,⟨⟨Z480,Z3983,Z7251,Z480⟩,⟨Z1198,Z4925,Z1198,Z1198⟩,⟨(R u39 Z1984 39),(R (R Z5716 u100 100) u127 127),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2844 56),Z6486,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3321,Z6742,(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4246 u126 126),(R Z7438 u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1411,(R Z5138 u100 100),Z1411,Z1411⟩,⟨Z2241,Z6034,Z2241,Z2241⟩⟩,⟨⟨Z244,Z3528,Z6869,Z244⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4583 u100 100) u126 126),Z7607,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,(R Z5305 u126 126),Z1553,Z1553⟩,⟨(R u64 Z2455 64),Z6196,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z365,Z3741,Z7114,Z365⟩,⟨Z1101,Z4804,Z7755,Z1101⟩,⟨Z1831,(R Z5570 u126 126),Z1831,Z1831⟩,⟨(R u113 Z2613 113),Z6354,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z505,(R Z4046 u127 127),(R Z7294 u80 80),Z505⟩,⟨(R u84 Z1232 84),Z4979,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z5772 u100 100) u126 126),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6534,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3370,Z6773,(R u1 Z89 1)⟩,⟨Z722,(R Z4366 u127 127),(R Z7463 u80 80),Z722⟩,⟨Z1445,Z5173,Z1445,Z1445⟩,⟨(R u45 Z2310 45),Z6066,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z284,Z3586,(R Z6941 u80 80),Z284⟩,⟨(R Z957 u20 20),(R Z4687 u126 126),Z7650,(R Z957 u20 20)⟩,⟨Z1620,Z5443,Z1620,Z1620⟩,⟨(R u113 Z2510 113),Z6240,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z385,Z3841,Z7165,Z385⟩,⟨Z1138,Z4842,Z7789,Z1138⟩,⟨Z1931,(R Z5611 u100 100),Z1931,Z1931⟩,⟨Z2731,Z6408,Z2731,Z2731⟩⟩,⟨⟨Z534,Z4080,Z7334,Z534⟩,⟨Z1307,(R Z5011 u127 127),Z1307,Z1307⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z5874,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R Z2997 u126 126),Z6578,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3427,Z6798,(R u65 Z127 65)⟩,⟨(R Z774 u80 80),Z4442,Z7503,(R Z774 u80 80)⟩,⟨(R u93 Z1485 93),Z5224,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z6114,Z2329,Z2329⟩⟩,⟨⟨Z300,Z3644,Z7022,Z300⟩,⟨(R u84 Z1020 84),Z4738,Z7688,(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5479 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),Z6276,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R Z7198 u80 80),(R u65 Z434 65)⟩,⟨Z1165,(R Z4892 u126 126),Z1165,Z1165⟩,⟨Z1961,(R Z5661 u126 126),Z1961,Z1961⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6450,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z563,Z4124,Z7366,Z563⟩,⟨Z1349,Z5059,Z1349,Z1349⟩,⟨(R u108 Z2164 108),Z5960,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6620,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 (R u108 Z3094 108) 124),Z6658,(R u1 Z8 1)⟩,⟨Z568,Z4147,Z7374,Z568⟩,⟨Z1356,Z5068,Z1356,Z1356⟩,⟨(R u108 Z2175 108),(R Z5970 u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩⟩,⟨⟨Z141,Z3452,Z6820,Z141⟩,⟨Z781,(R Z4476 u100 100),Z7510,Z781⟩,⟨(R u93 Z1490 93),Z5236,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6124,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3671,(R Z7038 u80 80),(R u39 Z320 39)⟩,⟨(R u84 Z1025 84),Z4745,Z7697,(R u84 Z1025 84)⟩,⟨Z1723,(R Z5498 u127 127),Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z6286,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3881,Z7207,(R u65 Z452 65)⟩,⟨Z1175,Z4904,Z1175,Z1175⟩,⟨Z1968,(R Z5679 u127 127),Z1968,Z1968⟩,⟨(R u39 Z2803 39),Z6460,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3267 64),Z6694,(R u65 Z30 65)⟩,⟨Z605,Z4196,(R Z7421 u80 80),Z605⟩,⟨Z1383,(R Z5117 u100 100),Z1383,Z1383⟩,⟨(R u108 Z2218 108),Z6008,(R u108 Z2218 108),(R u108 Z2218 108)⟩⟩,⟨⟨(R u84 Z184 84),Z3491,Z6848,(R u84 Z184 84)⟩,⟨Z797,(R Z4548 u126 126),Z7543,Z797⟩,⟨(R u29 Z1506 29),(R Z5271 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6170,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z354,Z3716,Z7085,Z354⟩,⟨(R u84 Z1041 84),Z4772,Z7733,(R u84 Z1041 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5536,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2586 49),(R Z6326 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z488,Z3994,Z7261,Z488⟩,⟨(R u56 Z1205 56),(R Z4936 u127 127),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z1994 39),Z5732,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6500,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3335,Z6754,(R u65 Z63 65)⟩,⟨Z685,(R Z4252 u127 127),(R Z7445 u80 80),Z685⟩,⟨Z1419,(R Z5146 u126 126),Z1419,Z1419⟩,⟨(R u108 Z2275 108),(R Z6044 u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨Z261,Z3540,Z6875,Z261⟩,⟨Z908,Z4600,Z7625,Z908⟩,⟨(R u29 Z1567 29),(R Z5421 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z6210,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z370,Z3765,Z7137,Z370⟩,⟨Z1111,Z4817,Z7761,Z1111⟩,⟨(R Z1844 u44 44),(R Z5580 u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2626,Z6368,Z2626,Z2626⟩⟩,⟨⟨Z510,Z4052,(R Z7299 u80 80),Z510⟩,⟨Z1241,(R Z4989 u126 126),Z1241,Z1241⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z5782 u100 100) u127 127),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2933 113),Z6548,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3378,(R Z6781 u80 80),(R u1 Z100 1)⟩,⟨Z741,(R Z4383 u100 100),(R Z7477 u80 80),Z741⟩,⟨Z1451,(R Z5182 u127 127),Z1451,Z1451⟩,⟨(R u109 Z2317 109),Z6082,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z289,Z3596,Z6951,Z289⟩,⟨(R u84 Z968 84),(R Z4703 u126 126),Z7658,(R u84 Z968 84)⟩,⟨Z1627,Z5459,Z1627,Z1627⟩,⟨(R u113 Z2515 113),Z6250,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z395,Z3852,Z7180,Z395⟩,⟨Z1144,Z4854,Z7806,Z1144⟩,⟨Z1942,(R Z5623 u126 126),Z1942,Z1942⟩,⟨(R u56 Z2750 56),Z6418,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z544,Z4087,Z7344,Z544⟩,⟨Z1318,(R (R Z5020 u100 100) u127 127),Z1318,Z1318⟩,⟨(R u109 Z2121 109),Z5902,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3021 u60 60),Z6588,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 (R u29 Z3115 29) 45),Z6666,(R u1 Z18 1)⟩,⟨Z576,Z4155,Z7386,Z576⟩,⟨Z1360,Z5091,Z1360,Z1360⟩,⟨Z2180,Z5980,Z2180,Z2180⟩⟩,⟨⟨(R Z162 u20 20),Z3458,Z6825,(R Z162 u20 20)⟩,⟨Z785,(R Z4508 u126 126),Z7523,Z785⟩,⟨(R u93 Z1494 93),Z5249,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z6132,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z331,Z3677,Z7064,Z331⟩,⟨(R u84 Z1029 84),Z4753,Z7703,(R u84 Z1029 84)⟩,⟨Z1737,Z5510,Z1737,Z1737⟩,⟨(R u113 Z2552 113),(R Z6300 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z462,Z3886,Z7238,Z462⟩,⟨Z1184,(R Z4911 u100 100),Z1184,Z1184⟩,⟨Z1973,(R Z5700 u126 126),Z1973,Z1973⟩,⟨(R (R Z2836 u103 103) u120 120),Z6472,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨Z35,(R u64 (R u56 Z3278 56) 64),Z6719,Z35⟩,⟨(R Z612 u80 80),Z4211,(R Z7428 u80 80),(R Z612 u80 80)⟩,⟨Z1403,Z5122,Z1403,Z1403⟩,⟨(R u108 Z2223 108),Z6016,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨(R u1 Z200 1),Z3498,Z6853,(R u1 Z200 1)⟩,⟨Z802,(R Z4553 u100 100),Z7555,Z802⟩,⟨(R u29 Z1510 29),Z5279,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2398 45),Z6178,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z358,Z3722,Z7091,Z358⟩,⟨(R u93 Z1070 93),(R Z4782 u126 126),Z7739,(R u93 Z1070 93)⟩,⟨Z1819,(R Z5545 u100 100),Z1819,Z1819⟩,⟨(R u49 Z2590 49),(R Z6334 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z496,(R Z4010 u100 100),Z7269,Z496⟩,⟨(R u56 Z1216 56),Z4961,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z1999 39),(R Z5742 u127 127),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 Z2853 56),Z6512,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3352,Z6759,(R u65 Z67 65)⟩,⟨Z695,Z4328,(R Z7451 u80 80),Z695⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5152 u100 100),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6052,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z268,Z3547,Z6887,Z268⟩,⟨(R u84 Z923 84),(R Z4620 u127 127),Z7638,(R u84 Z923 84)⟩,⟨(R u93 Z1581 93),(R Z5429 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),Z6218,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z374,Z3794,Z7146,Z374⟩,⟨Z1117,Z4826,Z7773,Z1117⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5597 u127 127),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6372,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z519,Z4064,(R Z7305 u80 80),Z519⟩,⟨(R u29 Z1255 29),(R Z5000 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2043,(R (R Z5816 u126 126) u127 127),Z2043,Z2043⟩,⟨Z2953,Z6556,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3393,(R Z6785 u80 80),(R u1 Z104 1)⟩,⟨Z748,(R Z4414 u126 126),(R Z7484 u80 80),Z748⟩,⟨(R u84 Z1456 84),Z5209,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2321 109),Z6094,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z293,Z3632,Z6983,Z293⟩,⟨(R u84 Z972 84),(R (R Z4730 u126 126) u127 127),Z7665,(R u84 Z972 84)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5467 u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2519 113),Z6258,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z402,Z3857,(R Z7190 u80 80),Z402⟩,⟨Z1148,(R Z4861 u100 100),Z7833,Z1148⟩,⟨Z1948,(R Z5637 u127 127),Z1948,Z1948⟩,⟨(R (R Z2781 u120 120) u126 126),Z6430,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z554,Z4100,Z7354,Z554⟩,⟨Z1323,(R Z5040 u126 126),Z1323,Z1323⟩,⟨Z2144,Z5935,Z2144,Z2144⟩,⟨(R u124 Z3029 124),Z6596,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 (R u93 Z3150 93) 109),Z6678,(R u65 Z22 65)⟩,⟨(R Z587 u44 44),Z4167,(R Z7402 u80 80),(R Z587 u44 44)⟩,⟨Z1367,(R Z5100 u126 126),Z1367,Z1367⟩,⟨Z2204,Z5988,Z2204,Z2204⟩⟩,⟨⟨(R Z166 u20 20),Z3464,Z6833,(R Z166 u20 20)⟩,⟨Z789,(R Z4516 u100 100),Z7533,Z789⟩,⟨(R u93 Z1498 93),(R Z5258 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z6146,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z343,Z3683,(R Z7071 u80 80),Z343⟩,⟨(R u84 Z1033 84),Z4757,Z7709,(R u84 Z1033 84)⟩,⟨(R Z1761 u100 100),(R Z5522 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2556 113),(R Z6307 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z472,Z3979,Z7244,Z472⟩,⟨Z1195,Z4922,Z1195,Z1195⟩,⟨(R u39 Z1978 39),(R Z5711 u100 100),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u56 Z2841 56),Z6480,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,(R Z6733 u80 80),(R u1 Z39 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4220,(R Z7434 u80 80),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1408,Z5132,Z1408,Z1408⟩,⟨Z2231,Z6024,Z2231,Z2231⟩⟩,⟨⟨(R u65 Z227 65),Z3505,Z6859,(R u65 Z227 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4567 u100 100),Z7600,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5297 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z6188,Z2435,Z2435⟩⟩,⟨⟨Z362,Z3737,Z7109,Z362⟩,⟨(R u93 Z1083 93),Z4801,Z7745,(R u93 Z1083 93)⟩,⟨Z1825,Z5552,Z1825,Z1825⟩,⟨(R u113 Z2604 113),(R Z6343 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z502,Z4030,Z7281,Z502⟩,⟨(R u84 Z1228 84),(R Z4969 u100 100),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2030,(R Z5756 u100 100),Z2030,Z2030⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6520,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,Z6769,(R u65 Z71 65)⟩,⟨(R Z719 u80 80),Z4336,(R Z7457 u80 80),(R Z719 u80 80)⟩,⟨(R u84 Z1441 84),(R Z5163 u126 126),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2299 45),Z6060,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z275,Z3581,(R Z6934 u80 80),Z275⟩,⟨Z934,(R Z4670 u127 127),Z7646,Z934⟩,⟨(R u93 Z1593 93),Z5436,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),(R Z6234 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z380,Z3823,Z7159,Z380⟩,⟨Z1134,Z4831,Z7784,Z1134⟩,⟨Z1924,(R Z5607 u127 127),Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z6386,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z528,Z4071,Z7312,Z528⟩,⟨(R u93 Z1292 93),Z5006,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2049 56),(R Z5855 u126 126),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z2976 124),Z6564,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3413,(R Z6790 u80 80),(R u65 Z118 65)⟩,⟨(R Z771 u80 80),(R Z4430 u100 100),Z7493,(R Z771 u80 80)⟩,⟨(R u29 Z1470 29),Z5217,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z6106,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z297,Z3639,Z7007,Z297⟩,⟨(R u84 Z1017 84),Z4734,Z7676,(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5474,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6270,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z406,Z3873,(R Z7194 u80 80),Z406⟩,⟨Z1155,(R (R Z4867 u100 100) u127 127),Z7840,Z1155⟩,⟨Z1954,(R Z5653 u100 100),Z1954,Z1954⟩,⟨(R Z2785 u126 126),Z6440,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z560,(R Z4119 u127 127),Z7362,Z560⟩,⟨Z1345,(R Z5049 u126 126),Z1345,Z1345⟩,⟨(R Z2157 u44 44),Z5954,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3080 124),Z6614,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3183,Z6683,(R u65 Z26 65)⟩,⟨Z594,(R Z4184 u126 126),(R Z7411 u80 80),Z594⟩,⟨Z1374,Z5110,Z1374,Z1374⟩,⟨(R Z2210 u44 44),Z5996,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨(R u84 Z175 84),Z3471,Z6840,(R u84 Z175 84)⟩,⟨Z793,Z4531,Z7537,Z793⟩,⟨(R u29 Z1502 29),Z5263,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z6156,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z350 u103 103),Z3708,(R Z7080 u80 80),(R Z350 u103 103)⟩,⟨(R u84 Z1037 84),(R Z4766 u126 126),Z7723,(R u84 Z1037 84)⟩,⟨(R u39 Z1770 39),(R Z5531 u127 127),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2576 49),(R Z6314 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z481,Z3984,Z7255,Z481⟩,⟨Z1199,Z4926,Z1199,Z1199⟩,⟨(R u39 Z1987 39),Z5718,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6488,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,Z6744,(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4247 u126 126),(R Z7439 u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1412,Z5139,Z1412,Z1412⟩,⟨(R u108 Z2269 108),Z6036,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨Z247,Z3531,Z6870,Z247⟩,⟨Z883,(R (R Z4584 u100 100) u126 126),Z7610,Z883⟩,⟨(R u29 Z1556 29),(R Z5306 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2457 u44 44),Z6198,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z366,Z3756,Z7123,Z366⟩,⟨Z1102,Z4806,Z7756,Z1102⟩,⟨Z1834,(R Z5571 u127 127),Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6356,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z506,(R Z4047 u127 127),(R Z7295 u80 80),Z506⟩,⟨(R u84 Z1233 84),Z4980,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u39 Z2034 39),(R (R Z5773 u100 100) u127 127),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u49 Z2895 49),Z6536,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3372,Z6774,(R u1 Z90 1)⟩,⟨Z724,Z4378,(R Z7464 u80 80),Z724⟩,⟨(R u124 Z1446 124),(R Z5176 u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2312 45),Z6068,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z285,Z3589,(R Z6942 u80 80),Z285⟩,⟨(R Z958 u20 20),(R Z4688 u126 126),Z7652,(R Z958 u20 20)⟩,⟨Z1623,(R Z5444 u100 100),Z1623,Z1623⟩,⟨(R u113 Z2511 113),Z6242,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z386,Z3843,(R Z7173 u80 80),Z386⟩,⟨Z1140,(R Z4847 u126 126),Z7794,Z1140⟩,⟨Z1935,(R Z5612 u100 100),Z1935,Z1935⟩,⟨Z2734,Z6410,Z2734,Z2734⟩⟩,⟨⟨Z535,(R Z4082 u100 100),Z7335,Z535⟩,⟨Z1309,(R Z5014 u100 100),Z1309,Z1309⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z5879,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z2999,Z6580,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3428,Z6800,(R u65 Z128 65)⟩,⟨Z776,Z4471,Z7504,Z776⟩,⟨(R u93 Z1486 93),(R Z5225 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z6115,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z308,Z3649,Z7023,Z308⟩,⟨(R u84 Z1021 84),Z4739,Z7689,(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5480 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6278,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3877,(R Z7199 u80 80),(R u65 Z440 65)⟩,⟨Z1167,(R Z4893 u127 127),Z1167,Z1167⟩,⟨Z1962,(R Z5666 u100 100),Z1962,Z1962⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6452,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z564,Z4130,Z7368,Z564⟩,⟨Z1350,Z5062,Z1350,Z1350⟩,⟨(R u108 Z2165 108),Z5962,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z3087 124),Z6622,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40031 ok40031)
