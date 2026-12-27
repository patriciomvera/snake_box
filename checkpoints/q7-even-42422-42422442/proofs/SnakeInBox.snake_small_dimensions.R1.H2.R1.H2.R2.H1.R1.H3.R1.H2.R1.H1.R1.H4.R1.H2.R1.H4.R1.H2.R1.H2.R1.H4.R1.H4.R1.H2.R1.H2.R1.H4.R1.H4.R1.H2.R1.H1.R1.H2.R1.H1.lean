import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s33297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 1062946279485440048) (lf 57349)) (node (lf 319523) (lf 954862082686738484) (lf 1098975073886847024) (lf 319523)) (node (lf 12953575601) (lf 918820094346887196) (lf 12953575601) (lf 12953575601)) (node (lf 1892547) (lf 7527136372163099492404) (lf 1892547) (lf 1892547))) (node (node (lf 40133315338247) (lf 3490125) (lf 7674476113383164837896) (lf 40133315338247)) (node (lf 8707655931444491223180) (lf 1135030262339436640) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476249731208) (lf 9150485867354883948574) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 963875881829974080) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6420178585566483398790) (lf 774708755769425936) (lf 7231952416195958210572) (lf 6420178585566483398790)) (node (lf 64324987412517) (lf 7822203192758487072784) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206733) (lf 138551351017536) (lf 15101206733) (lf 15101206733)) (node (lf 68727329300533) (lf 828747552714588168) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10671546503) (lf 11678277678) (lf 8560027923010472411158) (lf 10671546503)) (node (lf 16711688377) (lf 7895918118056491204636) (lf 16711688377) (lf 16711688377)) (node (lf 1827019) (lf 9298077842039919706156) (lf 1827019) (lf 1827019)) (node (lf 136905641238713) (lf 1130494775867523092) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597575) (lf 3326245) (lf 1130517868833275972) (lf 1597575)) (node (lf 1026919682161262724) (lf 954870336271843392) (lf 1044949469739221062) (lf 1026919682161262724)) (node (lf 97926090784102505085681668) (lf 94568603549726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 1008905281033994292) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3318163) (lf 7231952413996934955016) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 6346382602065745772560) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 9150593953745941037086) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484301) (lf 963880279876485192) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731956877) (lf 963877532305375248) (lf 6789140487533087719438) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 7084369458605781860368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 136353669906516) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 1107970729612066824) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416376969) (lf 16644333688) (lf 8707610890496253411364) (lf 12416376969)) (node (lf 1466539) (lf 7084324429206577840156) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 7084360467899201519662) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054703804) (lf 792718756635082774) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 138004682096710) (lf 4630683653)) (node (lf 1400875) (lf 918844288233209928) (lf 1400875) (lf 1400875)) (node (lf 12027736542807803314182) (lf 9150359766565317345310) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 7896125297933001785398) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217707533) (lf 3285391) (lf 8560226073697495678984) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 7084261372214724771856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 100067235512366) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 1117004866230616140) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 783715955829489692) (lf 9002839848374808018958) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 7527172381168909221904) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426780905495) (lf 8264925065921484406828) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775538391) (lf 936825693675937804) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10478164998020038606868) (lf 918841537910636588) (lf 7674728330355460833316) (lf 10478164998020038606868)) (node (lf 8389107741) (lf 9150368772665060474908) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 7527136368864564609070) (lf 6510338135) (lf 6510338135)) (node (lf 1729451534465302592) (lf 882795697320525860) (lf 1729451534465302592) (lf 1729451534465302592)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 1130534363923857512) (lf 2617319431)) (node (lf 90671650296583557193433100) (lf 1135019269370642508) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028805) (lf 8264952079822667284510) (lf 7047028805) (lf 7047028805)) (node (lf 13282196222757368004680) (lf 9150485886046581620800) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 17043571204107) (lf 3359103) (lf 8559955859918876213260) (lf 17043571204107)) (node (lf 864788446912544912) (lf 136349106503696) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53331750363153) (lf 136351522422836) (lf 53331750363153) (lf 53331750363153)) (node (lf 130857723101360) (lf 1135024762298269782) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 12147925139) (lf 10940039198) (lf 7674584206371291693076) (lf 12147925139)) (node (lf 66524279136309) (lf 954842294296150032) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967241) (lf 7822284272944942678060) (lf 8120967241) (lf 8120967241)) (node (lf 991351) (lf 738668412469018638) (lf 991351) (lf 991351))) (node (node (lf 12953313437) (lf 819750800632234030) (lf 936839987327451174) (lf 12953313437)) (node (lf 4228309023) (lf 7822284264148849655836) (lf 4228309023) (lf 4228309023)) (node (lf 794705) (lf 8265096203806836424750) (lf 794705) (lf 794705)) (node (lf 3293449) (lf 1044926383417786406) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155655) (lf 3522845) (lf 1107982275759226928) (lf 155655)) (node (lf 1400995) (lf 98966986276916) (lf 882806686732550200) (lf 1400995)) (node (lf 565315) (lf 9298113862040845713436) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 9150449850652492824628) (lf 1925283) (lf 1925283))) (node (node (lf 9740205138888510980100) (lf 3244369) (lf 7231763262812585050120) (lf 9740205138888510980100)) (node (lf 1433647) (lf 123153758814275) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 9150503881753393463326) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 9298276011418640646208) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898509) (lf 810737552788455440) (lf 936825693676290060) (lf 44531361898509)) (node (lf 93089501971846011145191444) (lf 9297942718657935556624) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206673) (lf 117661166649416) (lf 15101206673) (lf 15101206673)) (node (lf 139104933028083) (lf 85221278531592) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642887) (lf 12886237248) (lf 9076590800270807924758) (lf 14429642887)) (node (lf 516147) (lf 711654511487467548) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 9298113870836938735660) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933496) (lf 1130511268542185492) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1335443) (lf 3260711) (lf 1130533261996294212) (lf 1335443)) (node (lf 56628540203047) (lf 1008911876090257472) (lf 1108013059601662022) (lf 56628540203047)) (node (lf 125907840344261) (lf 109961766567966) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 7379562420672666271798) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3178857) (lf 7674728314962298044424) (lf 11476770955)) (node (lf 97318524477583) (lf 7084252365015470014480) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 1116979577463177246) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 1135017065716875336) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97316511015049) (lf 1116982327450206224) (lf 8560027918612425900046) (lf 97316511015049)) (node (lf 1499191) (lf 8264961079325340647440) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 136353804124246) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618382004) (lf 1130484879725854732) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1515657) (lf 1335422) (lf 7674638258362913259556) (lf 1515657)) (node (lf 2056363) (lf 7895981168451274506268) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 7896017207143898185774) (lf 15101305045) (lf 15101305045)) (node (lf 8523800687) (lf 137998776188950) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 138005219033158) (lf 11074084997)) (node (lf 11611234443) (lf 963880284506996808) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 7084333437505344225310) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 8265105215404137693238) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049483) (lf 3195253) (lf 9076861008551869251592) (lf 95118293049483)) (node (lf 35737416622097) (lf 9150296708473952649232) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040730767) (lf 116559910174766) (lf 16040730767) (lf 16040730767)) (node (lf 16040960209) (lf 963886876946251860) (lf 16040960209) (lf 16040960209))) (node (node (lf 12013723795) (lf 819740898585133084) (lf 1044913185855422478) (lf 12013723795)) (node (lf 100617327796375) (lf 9150485859658302554128) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 7084360466799689891884) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775308983) (lf 1044912087619141644) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12684861581) (lf 1008900880973979692) (lf 1071946878650204196) (lf 12684861581)) (node (lf 16980123837) (lf 7527082315773431414812) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 9150449847353957941294) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 1130517866685792292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 1071986464089030764) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 963886881576763476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416009) (lf 7896026205547059920926) (lf 5436416009) (lf 5436416009)) (node (lf 1621361843598311496) (lf 8265060184905422045248) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 25840603750411) (lf 3506559) (lf 6125057699778824273932) (lf 25840603750411)) (node (lf 7717953587) (lf 6641602564839673528336) (lf 7717953587) (lf 7717953587)) (node (lf 1513262256791027728) (lf 109963377180726) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577896691) (lf 1135043453995942008) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295670933) (lf 900806791725080606) (lf 9002803822876323872788) (lf 14295670933)) (node (lf 11511308769138242404404) (lf 963849493550907408) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1549304248956256328) (lf 9298023798844391161900) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 8121147449) (lf 882790748645785614) (lf 8121147449) (lf 8121147449))) (node (node (lf 12953313425) (lf 1008901984982138926) (lf 1107976775717666854) (lf 12953313425)) (node (lf 8523341855) (lf 9298023790048298139676) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 8265105211006091182126) (lf 843877) (lf 843877)) (node (lf 3211535) (lf 1071947981182058534) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 1130517868027969592) (lf 1106053)) (node (lf 10773132750418740527108) (lf 1116992774085738550) (lf 1071957873766481976) (lf 10773132750418740527108)) (node (lf 1614019) (lf 9298122869240100470812) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 900818889976905780) (lf 1876069) (lf 1876069))) (node (node (lf 9731907719) (lf 3178841) (lf 7231862342004387381256) (lf 9731907719)) (node (lf 61026184060943) (lf 1135043458626453624) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710733) (lf 8265096195010743402526) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726093) (lf 7896125307828606435400) (lf 15906726093) (lf 15906726093))) (node (node (lf 26939175837705) (lf 864770297789153296) (lf 6051198666989325418510) (lf 26939175837705)) (node (lf 101716973740197) (lf 7379508356586416799760) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 13422805064) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576181) (lf 1044920334828765192) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782145171) (lf 13691543628) (lf 1107967979624644630) (lf 118209782145171)) (node (lf 1548467) (lf 109961632350236) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 9298122878036193493036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 1044920335634071572) (lf 1040507) (lf 1040507)))) (node (node (node (lf 872488965) (lf 3391789) (lf 1130538759554515012) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 1135012670153392192) (lf 9076861061328427384936) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 136350046027806) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 8265006136212335362102) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 9002893888271801679880) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 7895909104260166680592) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323533) (lf 105564659515436) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 954875279644983372) (lf 1957999) (lf 1957999))) (node (node (lf 97316510998665) (lf 1134986279256612880) (lf 6494001589552452780046) (lf 97316510998665)) (node (lf 31339772698647) (lf 7379562399781945344016) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364884) (lf 138553498501216) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 792718755963994124) (lf 2023543) (lf 2023543))) (node (node (lf 253979) (lf 878297596391964716) (lf 9002803831672416895012) (lf 253979)) (node (lf 4362575917) (lf 774704906270769180) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 810743598894448686) (lf 14832804045) (lf 14832804045)) (node (lf 8523849793) (lf 1130531059885998102) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 1130533262801600592) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 109964250038344) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416071) (lf 8264925058224903012382) (lf 5436416071) (lf 5436416071)) (node (lf 16040927463) (lf 1008906380545622070) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049477) (lf 3449251) (lf 7231763265011608305676) (lf 95118293049477)) (node (lf 1369129474381414416) (lf 95667175669776) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 130855844003982) (lf 138550143057966) (lf 130855844003982) (lf 130855844003982)) (node (lf 16040730801) (lf 9298276022413756923988) (lf 16040730801) (lf 16040730801))) (node (node (lf 29139004465171) (lf 900805692213452828) (lf 8560226076996030562318) (lf 29139004465171)) (node (lf 135801968320663) (lf 8265060158517142978576) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272597) (lf 7084369473998944649260) (lf 6510272597) (lf 6510272597)) (node (lf 1117028513516011702) (lf 1071941932861472780) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1302559) (lf 1116999921515298860) (lf 8781587017975575740452) (lf 1302559)) (node (lf 16980091053) (lf 7084369465202851627036) (lf 16980091053) (lf 16980091053)) (node (lf 1827031) (lf 7896107279136445759534) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 1098968479434702884) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 1108015261108060268) (lf 9597689991)) (node (lf 103915728511141) (lf 1135023662652096579) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 7379562407478526738462) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 7896161332227578953792) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 96216999387275) (lf 1335363) (lf 7674584201973245181964) (lf 96216999387275)) (node (lf 16308936883) (lf 7822194185559232315408) (lf 16308936883) (lf 16308936883)) (node (lf 14027432081) (lf 138550679928886) (lf 14027432081) (lf 14027432081)) (node (lf 16309182643) (lf 698136016694919176) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256632915856606773254) (lf 1116979577060089886) (lf 9002947938064399990804) (lf 10256632915856606773254)) (node (lf 12416639157) (lf 9298275985030361579536) (lf 12416639157) (lf 12416639157)) (node (lf 614427) (lf 7896107278036934131756) (lf 614427) (lf 614427)) (node (lf 66528306077753) (lf 936833944174329870) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1843357) (lf 1135002774548742190) (lf 9002839867066505691184) (lf 1843357)) (node (lf 12819292335) (lf 8265042150715703230492) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 9150593962542034059310) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 882802294390292528) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1130537659237564472) (lf 1597573)) (node (lf 125906229502117) (lf 918839888039215168) (lf 1044942872669372484) (lf 125906229502117)) (node (lf 46734412161093) (lf 1008892086894460956) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 954862085505450036) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499205) (lf 3359067) (lf 7231916385199915925512) (lf 110510650499205)) (node (lf 34637770711055) (lf 138549404876924) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 8265105202209998159902) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 9298113886230101524552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10035244958226898321416) (lf 918841536031588368) (lf 6493929531958414721038) (lf 10035244958226898321416)) (node (lf 134702591025317) (lf 8264952072126085890064) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933397) (lf 138552156323916) (lf 5704933397) (lf 5704933397)) (node (lf 136905641205973) (lf 1071941932593037320) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237141) (lf 14362001443) (lf 7231871364596804927524) (lf 1237141)) (node (lf 1564851) (lf 136349911810076) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 1008900882987483180) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 1130537656821645332) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 138004279394374) (lf 1409392645)) (node (lf 1035927981531652258) (lf 105561572532288) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670170696942895236) (lf 7084324430306089467934) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 7896107283534492270646) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957888523) (lf 3244397) (lf 1062924286098456584) (lf 24740957888523)) (node (lf 8781505959783715651750) (lf 702640715162943504) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 117659287601196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648378493627318318) (lf 9150593979034708475980) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 11879456905) (lf 711654507528044572) (lf 7674638246268285353998) (lf 11879456905)) (node (lf 65424633159703) (lf 8265006115321614434320) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 16912466044) (lf 1761367) (lf 1761367)) (node (lf 69826975260727) (lf 882790748511567884) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1269899) (lf 864785690951942188) (lf 7674674287159932289060) (lf 1269899)) (node (lf 4094074909) (lf 7527055294175667142684) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 8264961095818015064110) (lf 14832738461) (lf 14832738461)) (node (lf 8389599329) (lf 1107970730551590934) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 1130538760359821392) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 1008918479804039244) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528713) (lf 7084360459103108497438) (lf 4899528713) (lf 4899528713)) (node (lf 16040911015) (lf 7527172407557188288576) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980976582794) (lf 3416479) (lf 6493920523659648335884) (lf 7527046286980976582794)) (node (lf 11879702673) (lf 112159850332176) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 109963242962996) (lf 1712209) (lf 1712209)) (node (lf 15638077617) (lf 9298167937122211463254) (lf 15638077617) (lf 15638077617))) (node (node (lf 10182981059645553156114) (lf 1116978477548462108) (lf 6493992585651732906004) (lf 10182981059645553156114)) (node (lf 9076626847213796245654) (lf 7896161305839299887120) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967255) (lf 9297978762848117375020) (lf 8120967255) (lf 8120967255)) (node (lf 2039929) (lf 698139315632504846) (lf 2039929) (lf 2039929))) (node (node (lf 10671546511) (lf 94568939765804) (lf 792724798580326438) (lf 10671546511)) (node (lf 4362592303) (lf 9297978754052024352796) (lf 4362592303) (lf 4362592303)) (node (lf 6510338129) (lf 7822338317239982850094) (lf 6510338129) (lf 6510338129)) (node (lf 3178761) (lf 91269867552806) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 5239505895649074839560) (lf 11208351879)) (node (lf 130304007577741) (lf 117656200593475) (lf 130304007577741) (lf 130304007577741)) (node (lf 114362699776136) (lf 9150449838557864919070) (lf 114362699776136) (lf 114362699776136)) (node (lf 1117020816129425608) (lf 954868682575216704) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10671480971) (lf 9663963152) (lf 7231916387398939181068) (lf 10671480971)) (node (lf 1482805) (lf 9297933711458680799248) (lf 1482805) (lf 1482805)) (node (lf 1843409) (lf 116561118134336) (lf 1843409) (lf 1843409)) (node (lf 68727329415221) (lf 738675560167014408) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 84023517546408279781031942) (lf 107212987940894) (lf 6789140491931134230550) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 6346391615862070296604) (lf 16711622839) (lf 16711622839)) (node (lf 1810635) (lf 7822338316140471222316) (lf 1810635) (lf 1810635)) (node (lf 8121032761) (lf 1071941932995690510) (lf 8121032761) (lf 8121032761))) (node (node (lf 15101075601) (lf 95665967882286) (lf 8560172052492199690288) (lf 15101075601)) (node (lf 1581121) (lf 7896125283639350624284) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1116988373556199470) (lf 1876163) (lf 1876163)) (node (lf 3211543) (lf 936845489918836784) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 90117) (lf 3440925) (lf 1130533260654116912) (lf 90117)) (node (lf 417827) (lf 963869282075697204) (lf 1107982273275805744) (lf 417827)) (node (lf 12953559217) (lf 7896161312436369653788) (lf 12953559217) (lf 12953559217)) (node (lf 1892515) (lf 7822284277342989189172) (lf 1892515) (lf 1892515))) (node (node (lf 40133315338245) (lf 3539277) (lf 9002641686692668473352) (lf 40133315338245)) (node (lf 8707709976289488486540) (lf 1135030259721961539) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 9298059819944828796958) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 9150593972437638709312) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 774698305241579536) (lf 7674674273965792755724) (lf 1187857)) (node (lf 31339638464533) (lf 7895990169053459496976) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432081) (lf 12885934144) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 1130504670667014152) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282224791) (lf 13087653934) (lf 8707601875600417259542) (lf 12282224791)) (node (lf 1116998273120780468) (lf 8264852999531353325596) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056415) (lf 918828890439909420) (lf 2056415) (lf 2056415)) (node (lf 136905708437736) (lf 792718756500865044) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1204363) (lf 3162407) (lf 1044942876092203076) (lf 1204363)) (node (lf 8412526040113556504708) (lf 963875879145463872) (lf 1062963868517138502) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 95668115193886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 9298276004821570879540) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3514795) (lf 828737102924939272) (lf 1006739467)) (node (lf 97318524510375) (lf 6420169578360718196752) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939107644646129676) (lf 9298167906335885885470) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484269) (lf 9150593976835685220424) (lf 16980484269) (lf 16980484269))) (node (node (lf 97316511015053) (lf 1008895936393117712) (lf 7231862345302922264590) (lf 97316511015053)) (node (lf 9002857885867424759956) (lf 7379517363785671557136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726246480931749908) (lf 138552693194836) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664330421) (lf 1130538755527983112) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1220745) (lf 16644595832) (lf 6789194542823244169252) (lf 1220745)) (node (lf 1466523) (lf 7379472334386467536924) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 7379508373079091216430) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054572732) (lf 1130504671606538262) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 134150821412934) (lf 4630814725)) (node (lf 3154485291) (lf 954873077803057219) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 9297933719155262193694) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 8265060179407863906358) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 3309935) (lf 8707800026287440527368) (lf 42334217805837)) (node (lf 1450033) (lf 7379409277394614468624) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 105564793733166) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958063) (lf 1135019264740130892) (lf 1958063) (lf 1958063))) (node (node (lf 3422740499) (lf 783712101566103580) (lf 882783596988366862) (lf 3422740499)) (node (lf 101717107859607) (lf 7822320286348798918672) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 9150368781461153497132) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775538359) (lf 936833944040112140) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10478164998020038606860) (lf 954857689941966892) (lf 936838887815823396) (lf 10478164998020038606860)) (node (lf 12953559221) (lf 9297942725255005323292) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 7822284274044454305838) (lf 8523620447) (lf 8523620447)) (node (lf 3162371) (lf 90170355925028) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 1099005862830047336) (lf 4764803079)) (node (lf 90673421238059478307651620) (lf 112158642372675) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 4899512329) (lf 9150395795362336374814) (lf 4899512329) (lf 4899512329)) (node (lf 1621361843598311524) (lf 9298059838636526469184) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 25839664226315) (lf 3383707) (lf 9002677717688710758412) (lf 25839664226315)) (node (lf 1466419) (lf 138548129792016) (lf 1466419) (lf 1466419)) (node (lf 1513262256791060552) (lf 138550545711156) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 130857454665904) (lf 9298276029010826690656) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 14295408787) (lf 774708756708950046) (lf 8560027921910960783380) (lf 14295408787)) (node (lf 66524816023607) (lf 8265105194513416765456) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549291054145634376) (lf 7896071249239915102252) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 8121147449) (lf 747682759824424974) (lf 8121147449) (lf 8121147449))) (node (node (lf 1302673) (lf 864786796906020910) (lf 1044926379994955814) (lf 1302673)) (node (lf 8523341879) (lf 7896071240443822080028) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 9150539919346505515054) (lf 15101321425) (lf 15101321425)) (node (lf 3326217) (lf 1130531060959739942) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286727) (lf 3359007) (lf 882806692436803640) (lf 286727)) (node (lf 1466531) (lf 98964502765620) (lf 7674728341350577111096) (lf 1466531)) (node (lf 581699) (lf 954848891365916700) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 9298023803242437673012) (lf 1990851) (lf 1990851))) (node (node (lf 1188989884648439812) (lf 3293521) (lf 7674485120582419595272) (lf 1188989884648439812)) (node (lf 26941189349391) (lf 123158389571680) (lf 26941189349391) (lf 26941189349391)) (node (lf 1925323) (lf 9298077834343338311710) (lf 1925323) (lf 1925323)) (node (lf 13429788191944845590572) (lf 1116998269160849472) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 26939175854089) (lf 810727102260609040) (lf 8560226075896518934540) (lf 26939175854089)) (node (lf 93091568025198314593337380) (lf 783705508455759888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 123158724870216) (lf 5839167571) (lf 5839167571)) (node (lf 136905641320661) (lf 137997836664840) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429905047) (lf 13422362659) (lf 936831191234428950) (lf 14429905047)) (node (lf 417835) (lf 94568469331996) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 954857687458938924) (lf 1728667) (lf 1728667)) (node (lf 136905708339384) (lf 85222083837972) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 1597587) (lf 3309863) (lf 1071964473856475204) (lf 1597587)) (node (lf 10846928735012479320070) (lf 1008913531800387648) (lf 1108015258624950342) (lf 10846928735012479320070)) (node (lf 117111478853765) (lf 116558836432926) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 7527136373262611120182) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3211625) (lf 8560172030501967134728) (lf 13624254603)) (node (lf 131403519221927) (lf 7379400270195359711248) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301381) (lf 1134993975972691998) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307497500845) (lf 7896161338824648720460) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114908697059465) (lf 1116971880478695440) (lf 8781388847497343172622) (lf 114908697059465)) (node (lf 31339772796967) (lf 9150404794865009737744) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 138552827412566) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150688575524852891828) (lf 698140415009931276) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 101165137297544) (lf 1032259) (lf 8560081973902582349860) (lf 101165137297544)) (node (lf 9224227824150015983770) (lf 8264916049926136627228) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 8264952088618760306734) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 936833944711200790) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 1044949473161969744) (lf 13221568645)) (node (lf 15772000427) (lf 1008916280780783688) (lf 15772000427) (lf 15772000427)) (node (lf 4899528773) (lf 7379481342685233922078) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 963870384271835190) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 3252619) (lf 5460875833932270125068) (lf 95117487743109)) (node (lf 35737416605713) (lf 9297870661063897497616) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040681615) (lf 117659421818926) (lf 16040681615) (lf 16040681615)) (node (lf 16040960177) (lf 9150593983432754987092) (lf 16040960177) (lf 16040960177))) (node (node (lf 14161207443) (lf 864780749122306076) (lf 1062927584633339918) (lf 14161207443)) (node (lf 135801968418983) (lf 900799098767605776) (lf 135801968418983) (lf 135801968418983)) (node (lf 135254360342678) (lf 7527082324569524437036) (lf 135254360342678) (lf 135254360342678)) (node (lf 135805995245751) (lf 1130531059214909452) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14832607389) (lf 1008913530458210348) (lf 1107975676206039076) (lf 14832607389)) (node (lf 12685058221) (lf 8264952078723155656732) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 9298023799943902789678) (lf 8523603999) (lf 8523603999)) (node (lf 3260675) (lf 1044925283906158628) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617434119) (lf 3293509) (lf 1130534364192292972) (lf 2617434119)) (node (lf 90673421238059478307602444) (lf 1008922871206674499) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874249) (lf 8264961087021922041886) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621361843598295112) (lf 9150503900445091135552) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 25840603750407) (lf 3539327) (lf 6493992581253686394892) (lf 25840603750407)) (node (lf 7717969971) (lf 7084324422609508073488) (lf 7717969971) (lf 7717969971)) (node (lf 14027432137) (lf 116560447045686) (lf 14027432137) (lf 14027432137)) (node (lf 16443662547) (lf 130852286586990) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230220957683957892) (lf 900827138461597726) (lf 936830091722801172) (lf 7822230220957683957892)) (node (lf 1405189058262908980) (lf 9150593946049359642640) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 761931) (lf 864785694911365164) (lf 761931) (lf 761931)) (node (lf 8121131113) (lf 1130511268139532302) (lf 8121131113) (lf 8121131113))) (node (node (lf 15100797073) (lf 1008901980485607470) (lf 9076861025044543668262) (lf 15100797073)) (node (lf 12953575607) (lf 864776898818342940) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 9150548926545760272430) (lf 876645) (lf 876645)) (node (lf 3244303) (lf 1130537658029604902) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 1130531062167699512) (lf 1138821)) (node (lf 10773348923200854310916) (lf 1135007172595253302) (lf 1107986671322316856) (lf 10773348923200854310916)) (node (lf 1663171) (lf 963856090620674076) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 8265060178308352278580) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499207) (lf 3211609) (lf 738665110377365512) (lf 110510650499207)) (node (lf 25841409253391) (lf 136350381621368) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 9150539910550412492830) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726061) (lf 8265060189303468556360) (lf 15906726061) (lf 15906726061))) (node (node (lf 44531361882121) (lf 900799095143424016) (lf 6789068429939049660430) (lf 44531361882121)) (node (lf 134702322573477) (lf 7527082309176361648144) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 116561923440716) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028069) (lf 1130531058946473992) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 118208171532423) (lf 13691805772) (lf 9076861016248450646038) (lf 118208171532423)) (node (lf 1548459) (lf 112160655638556) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 963864886713696300) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 1130531059751780372) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 114359611818054) (lf 1409359877)) (node (lf 100617059360903) (lf 1135012667535679552) (lf 9076897090125446414440) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 138549069316126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 9150449851752004452406) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 3342697) (lf 9076680864566774104072) (lf 1155085)) (node (lf 105015105872015) (lf 8264843985735028801552) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 109962706092076) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324271) (lf 8265105227498765598796) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 114908697043081) (lf 1135014318145765392) (lf 747675608167006222) (lf 114908697043081)) (node (lf 65424767508519) (lf 7527136352371890192400) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098995421161226388) (lf 15033417824) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69827109511255) (lf 792710508485935116) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1286299) (lf 810742501865848876) (lf 9076590807967389319204) (lf 1286299)) (node (lf 4362575901) (lf 6641611578635998052380) (lf 4362575901) (lf 4362575901)) (node (lf 16980353237) (lf 7084369475098456277038) (lf 16980353237) (lf 16980353237)) (node (lf 8523817057) (lf 1062934734277804054) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 1071971070926241872) (lf 11074183301)) (node (lf 1417261) (lf 954875276826345539) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 9150368773764572102686) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 9298276005921082507318) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 7674485122781442850828) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 100065222246416) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978771065159822) (lf 11677974574) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 15906709713) (lf 1117009264277127252) (lf 15906709713) (lf 15906709713))) (node (node (lf 46731190509587) (lf 954848888547205148) (lf 9076861011850404134926) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 9150503874056812068880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167561) (lf 7896026213243641315372) (lf 5839167561) (lf 5839167561)) (node (lf 9150697582724241866934) (lf 1098963530625744908) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10551816850382935736334) (lf 1135001675037114412) (lf 9002947946860493013028) (lf 10551816850382935736334)) (node (lf 16980091037) (lf 7527091322972686172188) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 9150485876150976970798) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 792724804284579878) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3227975) (lf 1130538762238869612) (lf 10134560903)) (node (lf 97318390243469) (lf 116556688949315) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 7822284265248361283614) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016101) (lf 8265096213702441074752) (lf 16712016101) (lf 16712016101))) (node (node (lf 9731956875) (lf 734172510832263184) (lf 8560027917512914272268) (lf 9731956875)) (node (lf 12282388627) (lf 7895981161854204739600) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 12214845494) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 698139315229851656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256777031044682629126) (lf 1134993975838007326) (lf 9076861015148939018260) (lf 10256777031044682629126)) (node (lf 136901614297269) (lf 1116971880881782800) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584825608356753915930) (lf 8265042159511796252716) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121131065) (lf 1044920335231418382) (lf 8121131065) (lf 8121131065))) (node (node (lf 1581201) (lf 1135002771931029550) (lf 9076626843361478115376) (lf 1581201)) (node (lf 12819292319) (lf 9298059818845317169180) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 9298167915131978907694) (lf 1892581) (lf 1892581)) (node (lf 3195157) (lf 1130511270421233712) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 107762541969476) (lf 1138823)) (node (lf 810742502000967812) (lf 918839882200670272) (lf 1107993268392083524) (lf 810742502000967812)) (node (lf 55531042086981) (lf 9298275991627431346204) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 963869284760207412) (lf 7852630117) (lf 7852630117))) (node (node (lf 13490004101) (lf 3391835) (lf 792708305905909768) (lf 13490004101)) (node (lf 61026049777679) (lf 138546921832515) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 9150548917749667250206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484325) (lf 954873080621727816) (lf 16980484325) (lf 16980484325))) (node (node (lf 10035389090457605750796) (lf 954852740864573456) (lf 675618014128947214) (lf 10035389090457605750796)) (node (lf 134702591025301) (lf 9150395787665754980368) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852433477) (lf 13691240524) (lf 7852433477) (lf 7852433477)) (node (lf 136905641205941) (lf 1130534357481406472) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10134659209) (lf 14362894422) (lf 747687702794911780) (lf 10134659209)) (node (lf 1564843) (lf 138548935098396) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 9298276000423524368428) (lf 6510321693) (lf 6510321693)) (node (lf 8389566573) (lf 1130538756333289492) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 2483134469) (lf 3457327) (lf 129752774836294) (lf 2483134469)) (node (lf 1035923583015338118) (lf 107215269642304) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172895966150788) (lf 7527046288075924013086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 8265042165009354391606) (lf 1892455) (lf 1892455))) (node (node (lf 15944059559941) (lf 3309933) (lf 1071931485487415304) (lf 15944059559941)) (node (lf 8781442908838841073806) (lf 86871082516496) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 123156845821996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958123) (lf 9298167931624653324364) (lf 1958123) (lf 1958123))) (node (node (lf 14026940553) (lf 10940022812) (lf 7231952417295469838350) (lf 14026940553)) (node (lf 93694038668630720082395158) (lf 9150449830861283524624) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986667591) (lf 6641611587432091074604) (lf 7986667591) (lf 7986667591)) (node (lf 65428660084791) (lf 1130511268005314572) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1286173) (lf 900814494413422636) (lf 8560118002699601379364) (lf 1286173)) (node (lf 8389107765) (lf 7822203199355556839452) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 9297978763947629002798) (lf 16980353181) (lf 16980353181)) (node (lf 8389599297) (lf 747687708499165220) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1062977065811017832) (lf 1105927)) (node (lf 59926672416805) (lf 1117004865827602499) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 7379508364282998194206) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 7822320312737077985344) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980775231620) (lf 3473789) (lf 6789068428839538032652) (lf 7527046286980775231620)) (node (lf 12953460909) (lf 116557896908816) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395977) (lf 112162266251316) (lf 53331750395977) (lf 53331750395977)) (node (lf 130857723298000) (lf 1008923972731666518) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10182981059645083369476) (lf 1134992876326379548) (lf 6789140490831622602772) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 8265096187314162008080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256201) (lf 819749698637578284) (lf 6510256201) (lf 6510256201)) (node (lf 66528440393833) (lf 698140415144149006) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14966579343) (lf 94566456254508) (lf 9076590809066900946982) (lf 14966579343)) (node (lf 4362592287) (lf 819740902544556060) (lf 4362592287) (lf 4362592287)) (node (lf 794719) (lf 8265060175009817395246) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 137999849930790) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3375437) (lf 6493884492663606050824) (lf 11208417415)) (node (lf 130303739076749) (lf 1117015863829921888) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 9298023791147809767454) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449976939) (lf 8265105220901695832128) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222795) (lf 10939924496) (lf 7674638245168773726220) (lf 11745222795)) (node (lf 31339638579237) (lf 774698309201002512) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712273) (lf 117660629778496) (lf 1712273) (lf 1712273)) (node (lf 68727597867093) (lf 747682759421771784) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671546515) (lf 11544059948) (lf 7231862349700968775702) (lf 10671546515)) (node (lf 12953526453) (lf 6641539521041959993372) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 7896125292435443646508) (lf 2056413) (lf 2056413)) (node (lf 136905775554793) (lf 1130534357884059662) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1008911880251736208) (lf 864790095440904244) (lf 936845484885590064) (lf 1008911880251736208)) (node (lf 4362543153) (lf 8265060165114212745244) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 1135002772065714222) (lf 1876131) (lf 1876131)) (node (lf 3277079) (lf 1130517867491098672) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3473693) (lf 1071953478740197424) (lf 155653)) (node (lf 1351843) (lf 1008905279020490804) (lf 8560226095687728234544) (lf 1351843)) (node (lf 12953526449) (lf 8265096193911231774748) (lf 12953526449) (lf 12953526449)) (node (lf 1990891) (lf 7896071253637961613364) (lf 1990891) (lf 1990891))) (node (node (lf 1188959098322862084) (lf 3178833) (lf 9076428662987640897544) (lf 1188959098322862084)) (node (lf 8707709974640019669132) (lf 1135030264486920288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 900806795349000222) (lf 1679563) (lf 1679563)) (node (lf 68726792478797) (lf 9298167925027583557696) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9346855575561) (lf 878296495001272336) (lf 9002839847275296391180) (lf 9346855575561)) (node (lf 64325255864341) (lf 8264925050528321617936) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206729) (lf 112163608428616) (lf 15101206729) (lf 15101206729)) (node (lf 112434528969722038816768052) (lf 882790748243132424) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429708439) (lf 12080930868) (lf 747680006213517334) (lf 14429708439)) (node (lf 499763) (lf 9150296715071022415900) (lf 499763) (lf 499763)) (node (lf 1826971) (lf 7896161321232462676012) (lf 1826971) (lf 1826971)) (node (lf 1121531563521933496) (lf 1130504671472320532) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1335435) (lf 3211559) (lf 1130531062973005892) (lf 1335435)) (node (lf 1368103) (lf 963877535526600768) (lf 1071971067906097222) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 100066161770526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1116991672091082804) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033271307) (lf 3162467) (lf 7674674271766769500168) (lf 5033271307)) (node (lf 97318524510351) (lf 6641530507245635469328) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114897932) (lf 1008893186406088734) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 9298276015816687157320) (lf 15906480301) (lf 15906480301))) (node (node (lf 114908697059469) (lf 1008885487811190800) (lf 738668408912248846) (lf 114908697059469)) (node (lf 9002839869819446395028) (lf 7822239221555506102288) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319301) (lf 14228111444) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513108) (lf 698136016963354636) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1515669) (lf 16912769148) (lf 7231916400593078714404) (lf 1515669)) (node (lf 2056371) (lf 7527046286976412385308) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 7527082325669036064814) (lf 6241755165) (lf 6241755165)) (node (lf 1139548160517701820) (lf 1130511268676403222) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 138005084799046) (lf 9463472261)) (node (lf 7181033515) (lf 963880277192015907) (lf 7181033515) (lf 7181033515)) (node (lf 12027736550504384708614) (lf 774706005782396958) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986864231) (lf 918834387998048310) (lf 7986864231) (lf 7986864231))) (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 9002947931467330224136) (lf 81000834017446539126980612)) (node (lf 35737416622125) (lf 7822131135164449013776) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027415695) (lf 109962840309806) (lf 14027415695) (lf 14027415695)) (node (lf 16040911023) (lf 9150548947436481200212) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 810737553593761820) (lf 7674728318260832927758) (lf 10134659219)) (node (lf 135802102669479) (lf 7896107262643771342864) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830145746) (lf 9297942734051098345516) (lf 135254830145746) (lf 135254830145746)) (node (lf 136905775440087) (lf 1130517865075179532) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 85837127663780156267462668) (lf 954857684640227372) (lf 1044925280483328036) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 783712105525526556) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 7896071250339426730030) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 137999715713060) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3195205) (lf 1130537662458789992) (lf 1543626759)) (node (lf 90673421184014633310388236) (lf 112163273293900) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259970569) (lf 9297969747952281223198) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 900825487046672448) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 25839664226311) (lf 3408255) (lf 6051207673089068548108) (lf 25839664226311)) (node (lf 3691421747) (lf 9664708624) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632368042000) (lf 12080627764) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 129757943038128) (lf 1117015861346893920) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 12147925125) (lf 864780749256523806) (lf 747678906701889556) (lf 12147925125)) (node (lf 66524816023605) (lf 9150548910053085855760) (lf 66524816023605) (lf 66524816023605)) (node (lf 1549304248285167688) (lf 8265006130714777223212) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 8121147497) (lf 792718756098211854) (lf 8121147497) (lf 8121147497))) (node (node (lf 1581215) (lf 900827139535339566) (lf 1071947978161831974) (lf 1581215)) (node (lf 4228243487) (lf 8265006121918684200988) (lf 4228243487) (lf 4228243487)) (node (lf 15101305041) (lf 9298113871936450363438) (lf 15101305041) (lf 15101305041)) (node (lf 3244301) (lf 1062940781927301158) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548871) (lf 3408159) (lf 1130511270958104632) (lf 548871)) (node (lf 1351717) (lf 1008906383028650038) (lf 936849882932101176) (lf 1351717)) (node (lf 614467) (lf 8265105201110486532124) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 864790092957876276) (lf 1990819) (lf 1990819))) (node (node (lf 1188989885118226438) (lf 3375445) (lf 8559928836122088685576) (lf 1188989885118226438)) (node (lf 26941189316623) (lf 1135043456478969976) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 918821193858514974) (lf 1663115) (lf 1663115)) (node (lf 13429720636300764741676) (lf 1135012667670364224) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44531361898505) (lf 819744752043212816) (lf 9076734909961325903884) (lf 44531361898505)) (node (lf 93091568025198314593337364) (lf 6715425569931664982032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 136352864600136) (lf 14430150867) (lf 14430150867)) (node (lf 136905641320629) (lf 936833943771676680) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 100615985488019) (lf 13423108168) (lf 1044917583901933590) (lf 100615985488019)) (node (lf 94905178124558540946620442) (lf 95667980976156) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 8265105209906579554348) (lf 2056395) (lf 2056395)) (node (lf 136905574121656) (lf 137998641971220) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 1098986071620747332) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1116998268757762112) (lf 1108016358136594502) (lf 10847144907794593103878)) (node (lf 125907571875973) (lf 117658348077086) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 7822284278442500816950) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3228009) (lf 8707745983091911983112) (lf 11476787339)) (node (lf 105015240155279) (lf 7526974222785304559632) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323589) (lf 95669054717996) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 8265096220299510841420) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14026940559) (lf 1116999919636250640) (lf 9002749776382260445198) (lf 14026940559)) (node (lf 31339772796951) (lf 9297978747454954586128) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098999269653364932) (lf 14362329174) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298262528114529304756) (lf 738675560435449868) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269787) (lf 1597566) (lf 8707655926492527198244) (lf 1269787)) (node (lf 1548349) (lf 9150359765465805717532) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 9150395804158429397038) (lf 16980386013) (lf 16980386013)) (node (lf 8523849849) (lf 1130517865746268182) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 10000375941) (lf 3211577) (lf 1130531063778312272) (lf 10000375941)) (node (lf 11745452171) (lf 1135017070347386952) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 7822203200455068467230) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 9150593966940080570422) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787525) (lf 3277175) (lf 6051171644292049518604) (lf 112709673787525)) (node (lf 1369121227842879504) (lf 711647914417700880) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 130856783577290) (lf 123156980039726) (lf 130856783577290) (lf 130856783577290)) (node (lf 16040927441) (lf 9298167936022699835476) (lf 16040927441) (lf 16040927441))) (node (node (lf 7748434236364146507923) (lf 864776894858919964) (lf 1071934784022298638) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 7822338300747308433424) (lf 105015642742935) (lf 105015642742935)) (node (lf 135254830145686) (lf 8264952087519248678956) (lf 135254830145686) (lf 135254830145686)) (node (lf 1117028513516142806) (lf 1062934733606715404) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 103914386137229) (lf 1116987276527599660) (lf 8560226089090658467876) (lf 103914386137229)) (node (lf 16980091061) (lf 9297969746852769595420) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 864786794422992942) (lf 15101321431) (lf 15101321431)) (node (lf 3285391) (lf 1062939682415673380) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764917767) (lf 3342661) (lf 1099008061853302892) (lf 4764917767)) (node (lf 97318390292645) (lf 1008922877850550356) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028745) (lf 9297978755151535980574) (lf 7047028745) (lf 7047028745)) (node (lf 16712016103) (lf 9298077853035035983936) (lf 16712016103) (lf 16712016103))) (node (node (lf 81604190059559036492267526) (lf 3244417) (lf 6789140486433576091660) (lf 81604190059559036492267526)) (node (lf 12282405043) (lf 7379472327789397770256) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 123157516910646) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 698134917183275016) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 954849988058832926) (lf 1071938082557181972) (lf 1237015)) (node (lf 1405189058732695606) (lf 9298167898639304491024) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1007709) (lf 7527172396562072010796) (lf 1007709) (lf 1007709)) (node (lf 991349) (lf 85221681184782) (lf 991349) (lf 991349))) (node (node (lf 1286289) (lf 1008913530592428078) (lf 828759093157494832) (lf 1286289)) (node (lf 12953575599) (lf 7527172387765978988572) (lf 12953575599) (lf 12953575599)) (node (lf 827459) (lf 9298122879135705120814) (lf 827459) (lf 827459)) (node (lf 3375377) (lf 1107976778201088038) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1062950677531951160) (lf 1204357)) (node (lf 10773348927598900822020) (lf 900825483422752832) (lf 9076861034940148318264) (lf 10773348927598900822020)) (node (lf 1728707) (lf 9150593952646429409308) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 918833288486420532) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490004103) (lf 3277145) (lf 7674584199774221926408) (lf 13490004103)) (node (lf 61026049810471) (lf 136347898544195) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 9298113863140357341214) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 918844283602698312) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44533509398541) (lf 900809545336029200) (lf 666610814874189838) (lf 44533509398541)) (node (lf 103916265447589) (lf 7822230214356251344912) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 123158993305676) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028053) (lf 1062934733338279944) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118209782210711) (lf 14227767331) (lf 6494001601647080685604) (lf 118209782210711)) (node (lf 1548443) (lf 116558702215196) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 9150593961442522431532) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 1062934734143586324) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483101701) (lf 3506477) (lf 138002668585030) (lf 2483101701)) (node (lf 127005875364007) (lf 1135014321366990912) (lf 9076870070726705397868) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 10604232734) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 9298023804341949300790) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944059559947) (lf 3178861) (lf 936823494653034504) (lf 15944059559947)) (node (lf 131403384938639) (lf 9150287701274697891856) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 112161729380396) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291503) (lf 9298122895628379537484) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14026940557) (lf 89619862372368) (lf 6789194530728616263694) (lf 14026940557)) (node (lf 65424767508503) (lf 7822284257551779889168) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 138555109113976) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827109511223) (lf 828747552983023628) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1302683) (lf 819749701120606252) (lf 7231952429390097743908) (lf 1302683)) (node (lf 8389140541) (lf 7084333436405832597532) (lf 8389140541) (lf 8389140541)) (node (lf 14832803997) (lf 7379517380278345973806) (lf 14832803997) (lf 14832803997)) (node (lf 8523817025) (lf 1071941933532561430) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 13221666949) (lf 3473723) (lf 1130534362313244752) (lf 13221666949)) (node (lf 26941055131685) (lf 963882476215304259) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 9297942726354516951070) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 1116992771602710582) (lf 15638257831) (lf 15638257831))) (node (node (lf 7526974222789667537028) (lf 3219847) (lf 8559928838321111941132) (lf 7526974222789667537028)) (node (lf 11879702701) (lf 105562780467216) (lf 11879702701) (lf 11879702701)) (node (lf 130856783577230) (lf 100067638165556) (lf 130856783577230) (lf 130856783577230)) (node (lf 15906709681) (lf 1135023662786642004) (lf 15906709681) (lf 15906709681))) (node (node (lf 46732801187861) (lf 963856087936163868) (lf 6051207677487115059220) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 9298077826646756917264) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120885333) (lf 8264961094718503436332) (lf 8120885333) (lf 8120885333)) (node (lf 1117028512710705334) (lf 1130537656284774412) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10551960982613777399830) (lf 1135001672419401772) (lf 9076734923155465437220) (lf 10551960982613777399830)) (node (lf 1564735) (lf 7896026204447548293148) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 9298059828740921819182) (lf 1826975) (lf 1826975)) (node (lf 3482023) (lf 882796796832153638) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 1108016360619688046) (lf 11208302727)) (node (lf 130304007577765) (lf 1008923970718318659) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 7896071241543333707806) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 9150539929242110165056) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731956871) (lf 702640711203520528) (lf 6789149493632830849036) (lf 9731956871)) (node (lf 16308953267) (lf 8264916043329066860560) (lf 16308953267) (lf 16308953267)) (node (lf 1712329) (lf 109964048269376) (lf 1712329) (lf 1712329)) (node (lf 2007157) (lf 1130484879457419272) (lf 2007157) (lf 2007157))) (node (node (lf 10256777044238822162438) (lf 1135014319085289502) (lf 6125057705276382412822) (lf 10256777044238822162438)) (node (lf 12953526455) (lf 1134986279391297552) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 9298059827641410191404) (lf 1827037) (lf 1827037)) (node (lf 991337) (lf 1130531059349127182) (lf 991337) (lf 991337))) (node (node (lf 1843345) (lf 1135014320159031342) (lf 882802288686039088) (lf 1843345)) (node (lf 12819226783) (lf 900805695837372444) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 1008901982499110958) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 96767425691696) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 138001863196740) (lf 1204359)) (node (lf 1026919682631049378) (lf 954868685058244672) (lf 9002947964452679057476) (lf 1026919682631049378)) (node (lf 46734412128261) (lf 1116978477951549468) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 9150593965840568942644) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490069641) (lf 3473755) (lf 7674638242969750470664) (lf 13490069641)) (node (lf 91276186993368266130636814) (lf 138551552360572) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344237589254090412032012) (lf 9298122870339612098590) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676941) (lf 8265105225299742343240) (lf 15906676941) (lf 15906676941))) (node (node (lf 10035389090457605734408) (lf 954842291477438480) (lf 6125057700878335901710) (lf 10035389090457605734408)) (node (lf 134702322458773) (lf 9297969740255699828752) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704818709) (lf 117661971955796) (lf 5704818709) (lf 5704818709)) (node (lf 136905641074869) (lf 1098963530357309448) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1237129) (lf 15033720928) (lf 7674593222366639472676) (lf 1237129)) (node (lf 1564827) (lf 10470015004) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 1116987274044571692) (lf 6241820749) (lf 6241820749)) (node (lf 114852565098911132447113276) (lf 738675561106538518) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630618117) (lf 3506479) (lf 138004547862598) (lf 4630618117)) (node (lf 1035927981061849222) (lf 918844280247222307) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504451858498) (lf 7895981169550786134046) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449944167) (lf 9298059833138968330294) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957921293) (lf 3162479) (lf 1098953083654291464) (lf 24740957921293)) (node (lf 8781505959783715651726) (lf 6420178585559972954128) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 136350985551916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943791) (lf 1008918475173527628) (lf 16040943791) (lf 16040943791))) (node (node (lf 114910844559497) (lf 774708756574732316) (lf 828740401459822606) (lf 114910844559497)) (node (lf 93696104730989123407855654) (lf 9298023783451228373008) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839052823) (lf 7084333445201925619756) (lf 5839052823) (lf 5839052823)) (node (lf 69826975031351) (lf 85221546967052) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478020865789331144716) (lf 900827139401121836) (lf 8707691955289546227748) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 7895990175650529263644) (lf 4094009373) (lf 4094009373)) (node (lf 9298167940976408625308) (lf 819750798149206062) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389402689) (lf 792723704772952100) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1130533264412213352) (lf 1006706695)) (node (lf 59926672416781) (lf 1117004870861127756) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436416069) (lf 7527082316872943042590) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365787996326) (lf 7896107289032050409536) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 7527046286980976582788) (lf 3506557) (lf 7231790286609372577804) (lf 7527046286980976582788)) (node (lf 11879686289) (lf 117657408552976) (lf 11879686289) (lf 11879686289)) (node (lf 44535388905489) (lf 116560312827956) (lf 44535388905489) (lf 44535388905489)) (node (lf 130857723297968) (lf 9298276023513268551766) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10182981059645553156100) (lf 1135014318951071772) (lf 7231862348601457147924) (lf 10182981059645553156100)) (node (lf 1515577) (lf 9150539902853831098384) (lf 1515577) (lf 1515577)) (node (lf 8120967253) (lf 7379562415175108132908) (lf 8120967253) (lf 8120967253)) (node (lf 8121147509) (lf 738668406630473742) (lf 8121147509) (lf 8121147509))) (node (node (lf 8191210140077751713934) (lf 107213927465004) (lf 828753595599355942) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 7379562406379015110684) (lf 8523358271) (lf 8523358271)) (node (lf 6510321745) (lf 918829989951537198) (lf 6510321745) (lf 6510321745)) (node (lf 3227913) (lf 936839992360697894) (lf 3227913) (lf 3227913)))) (node (node (node (lf 747680011046158471) (lf 3391821) (lf 6789032397843495747592) (lf 747680011046158471)) (node (lf 6936768500368374268044) (lf 1117015860944044099) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127556839309448) (lf 864777998329970718) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040960235) (lf 9150548936441364922432) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480967) (lf 9664225296) (lf 8707655913298387664908) (lf 10671480967)) (node (lf 31339638579221) (lf 7084333429808762830864) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085556937) (lf 123158187999296) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727597867061) (lf 792718755695558664) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159251) (lf 11543273516) (lf 738672806958759958) (lf 12282159251)) (node (lf 136902151184565) (lf 7084261378811794538524) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810587) (lf 8265060173910305767468) (lf 1810587) (lf 1810587)) (node (lf 136905775554745) (lf 1130485979774369812) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1335331) (lf 864790088998453300) (lf 1044931877553094704) (lf 1335331)) (node (lf 11806208975238779568176) (lf 9150503880653881835548) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 8264961099116549947444) (lf 1925351) (lf 1925351)) (node (lf 3326231) (lf 1044931880975925296) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 90119) (lf 3490077) (lf 1098975076504469552) (lf 90119)) (node (lf 1368227) (lf 1135006073083625524) (lf 9076861030542101807152) (lf 1368227)) (node (lf 869299194305118384) (lf 9150539909450900865052) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925315) (lf 8265006135112823734324) (lf 1925315) (lf 1925315))) (node (node (lf 9740205138888510980100) (lf 3211601) (lf 6493893499862860808200) (lf 9740205138888510980100)) (node (lf 8707709976289488437388) (lf 123156242088032) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772262603) (lf 8265060166213724373022) (lf 15772262603) (lf 15772262603)) (node (lf 59930162339885) (lf 1008911878103760960) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 26939175854093) (lf 783715955024183312) (lf 7674728317161321299980) (lf 26939175854093)) (node (lf 64324987297813) (lf 9150368766067990708240) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 116561655005256) (lf 14027399313) (lf 14027399313)) (node (lf 112434676557187076642734132) (lf 1130511267736879112) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12282159239) (lf 12215148598) (lf 792716002487304214) (lf 12282159239)) (node (lf 499755) (lf 9297870667660967264284) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 8265096202707324796972) (lf 1728715) (lf 1728715)) (node (lf 136905708437688) (lf 882790749048438804) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1597579) (lf 3227943) (lf 1062957274601717828) (lf 1597579)) (node (lf 30239724199943) (lf 1008911880586788928) (lf 1071984262045827142) (lf 30239724199943)) (node (lf 117111747322053) (lf 105563719991326) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 1135006070600597556) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3309923) (lf 882780298453483528) (lf 9597722763)) (node (lf 105015240155303) (lf 6715317483540607893520) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724082885) (lf 9298275992726942973982) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 1117002667207360584) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956873) (lf 1116971880478433296) (lf 7674584203072756809742) (lf 9731956873)) (node (lf 9002857885867424645268) (lf 7896026197850478526480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 123159664394326) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513076) (lf 698139315498287116) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12416360585) (lf 16913031292) (lf 792723699068698660) (lf 12416360585)) (node (lf 1400987) (lf 7822194192156302082076) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 7822230230848925761582) (lf 8389369885) (lf 8389369885)) (node (lf 9335178535360133824700) (lf 85222218055702) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 135250333057094) (lf 10000343173)) (node (lf 11745468587) (lf 963880277192015939) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 6641611579735509680158) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 954863185017077814) (lf 7449927751) (lf 7449927751))) (node (node (lf 112709673787531) (lf 3482023) (lf 9076734907762302648328) (lf 112709673787531)) (node (lf 26941189365777) (lf 7895918111459421437968) (lf 26941189365777) (lf 26941189365777)) (node (lf 14966988943) (lf 112161863598126) (lf 14966988943) (lf 14966988943)) (node (lf 16040960233) (lf 9298122900026426048596) (lf 16040960233) (lf 16040960233))) (node (node (lf 14161191059) (lf 819744752848519196) (lf 936826793187917838) (lf 14161191059)) (node (lf 135802102669463) (lf 8265042144118633463824) (lf 135802102669463) (lf 135802102669463)) (node (lf 122060220809366) (lf 783720901618548780) (lf 122060220809366) (lf 122060220809366)) (node (lf 136905775440055) (lf 1044920335097200652) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10537312397) (lf 1008900885470511148) (lf 1062939679261245476) (lf 10537312397)) (node (lf 12953559197) (lf 7084360458003596869660) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 8265006131814288850990) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 936838892849070116) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 1108013062084804712) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 963886874261880899) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 810734802801426462) (lf 7047094345) (lf 7047094345)) (node (lf 13282196222757368004680) (lf 7896125303430559924288) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 25840603766799) (lf 3441023) (lf 6789077436038792790028) (lf 25840603766799)) (node (lf 3557187603) (lf 6420241635954756255760) (lf 3557187603) (lf 3557187603)) (node (lf 1513254010118275088) (lf 105565330604086) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7986913395) (lf 1135030259856408672) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295408773) (lf 864777994370547742) (lf 792714902975676436) (lf 14295408773)) (node (lf 1405158271937331252) (lf 9298122862643030704144) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1549304248956272712) (lf 9150449846254446313516) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 66528440295481) (lf 828747553117241358) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1843359) (lf 954858789453594670) (lf 1098969576328708134) (lf 1843359)) (node (lf 8523341871) (lf 9150449837458353291292) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095056) (lf 954858786970566702) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162383) (lf 1130533259983028262) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 138001057890360) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 1008906378532118582) (lf 1044936275599605816) (lf 29140078338053)) (node (lf 680003) (lf 9150548916650155622428) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 7527172400960118521908) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1188989885118226436) (lf 3424597) (lf 6493992579054663139336) (lf 1188989885118226436)) (node (lf 61026184060967) (lf 1135043453861691459) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 7896161313535881281566) (lf 1679437) (lf 1679437)) (node (lf 16980484331) (lf 7822338331533634011208) (lf 16980484331) (lf 16980484331))) (node (node (lf 44533509398543) (lf 864780748316999696) (lf 9076861010750892507148) (lf 44533509398543)) (node (lf 93091568025196665124454420) (lf 7084360451406527102992) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309199059) (lf 138551887888456) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576213) (lf 1130517864806744072) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118208171532435) (lf 13423370312) (lf 1071939182068809750) (lf 118208171532435)) (node (lf 1564861) (lf 105563585773596) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 9150548925446248644652) (lf 1663131) (lf 1663131)) (node (lf 1024123) (lf 1130517865612050452) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1089541) (lf 3375405) (lf 1130537660042870852) (lf 1089541)) (node (lf 10847144912192639614982) (lf 1116999922857476160) (lf 9076861048134287851600) (lf 10847144912192639614982)) (node (lf 125908377247941) (lf 123155906297886) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 7896071254737473241142) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3260777) (lf 8781532959386884407304) (lf 13624270987)) (node (lf 131403519221903) (lf 7822122127965194256400) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724033677) (lf 98967589650476) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 9150539935839179931724) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731940489) (lf 1134996725959720976) (lf 9076536752677232869390) (lf 9731940489)) (node (lf 34638441930775) (lf 819734305474789392) (lf 34638441930775) (lf 34638441930775)) (node (lf 990909030104334484) (lf 136354475212896) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040562678857908) (lf 747682759690207244) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 237595) (lf 783720904101576748) (lf 8781442902787499622436) (lf 237595)) (node (lf 4362575925) (lf 9297933718055750565916) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 9297969756748374245422) (lf 15101304989) (lf 15101304989)) (node (lf 8523849825) (lf 1044920335768289302) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 11074117765) (lf 3277113) (lf 1062963871671484496) (lf 11074117765)) (node (lf 15772016811) (lf 109959619084355) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 7895990176750040891422) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 9298167919530025418806) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552868493) (lf 3309943) (lf 6493893502061884063756) (lf 112711552868493)) (node (lf 1369129474381430800) (lf 94567664025616) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 122059750981774) (lf 136351119769646) (lf 122059750981774) (lf 122059750981774)) (node (lf 16040927409) (lf 1008922873220038740) (lf 16040927409) (lf 16040927409))) (node (node (lf 1220629) (lf 900809546141335580) (lf 1107963581578133518) (lf 1220629)) (node (lf 135802505322663) (lf 7896125277042280857616) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951382) (lf 810742499382820908) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1117028513516142774) (lf 1130533258238197772) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 8117414155484147122316) (lf 1116987273641484332) (lf 8707800041680603316260) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 810733703289798684) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 7822320302841473335342) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 1071946881670430756) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 1130537662727225452) (lf 4765048839)) (node (lf 130303739125901) (lf 1117009268907638868) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 819742002056183838) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 918839885556187200) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961448974183116652550) (lf 3342721) (lf 738667309400621068) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 7527046280379342618640) (lf 12148170899) (lf 12148170899)) (node (lf 1712333) (lf 136351656640566) (lf 1712333) (lf 1712333)) (node (lf 16577880243) (lf 1130480481410842632) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 1008893184392585246) (lf 1107966880113016852) (lf 47832447049751)) (node (lf 1405189058732695604) (lf 1008885489824694288) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1007711) (lf 7822320301741961707564) (lf 1007711) (lf 1007711)) (node (lf 8121131113) (lf 137998239318030) (lf 8121131113) (lf 8121131113))) (node (node (lf 1581213) (lf 1116988376039227438) (lf 7674674293757002055728) (lf 1581213)) (node (lf 12953575583) (lf 7822320292945868685340) (lf 12953575583) (lf 12953575583)) (node (lf 843811) (lf 963865986225324078) (lf 843811) (lf 843811)) (node (lf 3408145) (lf 828759098861748272) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1130533261190987832) (lf 1335429)) (node (lf 99517413499013) (lf 900827140743299136) (lf 936856480001867844) (lf 99517413499013)) (node (lf 1613893) (lf 9298167905236374257692) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 8265096207105371308084) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731907717) (lf 3342681) (lf 6789194527430081380360) (lf 9731907717)) (node (lf 61026049810447) (lf 136352529105016) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162573) (lf 954849990877544478) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 7896161336625625464904) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44533509398537) (lf 900827137522073616) (lf 6051207674188580175886) (lf 44533509398537)) (node (lf 101716973625493) (lf 7896017190651223769104) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 136353133035596) (lf 1744981) (lf 1744981)) (node (lf 139104933028021) (lf 1130533257969762312) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7896026205551422750854) (lf 14228676692) (lf 6789149506826970382372) (lf 7896026205551422750854)) (node (lf 2056381) (lf 123155772080156) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 9298167914032467279916) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 1130533258775068692) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630585349) (lf 3522861) (lf 127553751547974) (lf 4630585349)) (node (lf 819750800901554310) (lf 105564056043584) (lf 9076897092324469669996) (lf 819750800901554310)) (node (lf 8412634141899923931268) (lf 6641602572536254922782) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 864791192469504054) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740152582155) (lf 3195245) (lf 1044909887320539144) (lf 24740152582155)) (node (lf 7010555477762724118670) (lf 9297861653864642740240) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 116559775957036) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584176538450182190) (lf 963882478899740748) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 114910844559501) (lf 79173293465616) (lf 792711604440793102) (lf 114910844559501)) (node (lf 30239992635415) (lf 7896071233846752313360) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653250196) (lf 16644030584) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440148023) (lf 1130504670935449612) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269907) (lf 864785697394393132) (lf 828752496087728164) (lf 1269907)) (node (lf 4094074925) (lf 7379481341585722294300) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 7896026214343152943150) (lf 16980353229) (lf 16980353229)) (node (lf 8523620417) (lf 1130537656955863062) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 1130537660848177232) (lf 13221798021)) (node (lf 59926672416811) (lf 1008918473160097859) (lf 59926672416811) (lf 59926672416811)) (node (lf 7047028807) (lf 783713205037154334) (lf 7047028807) (lf 7047028807)) (node (lf 16577847527) (lf 1135007170112225334) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 6051198665889813790732) (lf 7527046280383705464964)) (node (lf 12953460911) (lf 109960827043856) (lf 12953460911) (lf 12953460911)) (node (lf 130856783528078) (lf 105565196386356) (lf 130856783528078) (lf 130856783528078)) (node (lf 15906513073) (lf 9150593984532266614870) (lf 15906513073) (lf 15906513073))) (node (node (lf 10182981046450943836164) (lf 1008892084880957468) (lf 6125057704176870785044) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 918813497277120528) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272585) (lf 9150404810258172526636) (lf 6510272585) (lf 6510272585)) (node (lf 1112522164304265398) (lf 1107970729880502284) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10551960982613777399822) (lf 1135014320024813612) (lf 9076861023945032040484) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 8264961085922410414108) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 900815591442022446) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 1130511269750145062) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 1130538762775740532) (lf 10134610055)) (node (lf 103915728511117) (lf 1008923977362178134) (lf 103915728511117) (lf 103915728511117)) (node (lf 127557309112516) (lf 8265006123018195828766) (lf 127557309112516) (lf 127557309112516)) (node (lf 16712016073) (lf 9298113881832055013440) (lf 16712016073) (lf 16712016073))) (node (node (lf 11745239183) (lf 711647910458277904) (lf 6789194529629104635916) (lf 11745239183)) (node (lf 8929043885775664726162) (lf 9150359758868735950864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027399313) (lf 112163071557696) (lf 14027399313) (lf 14027399313)) (node (lf 68727329415253) (lf 698140414741495816) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10256777044239291965446) (lf 86869874860062) (lf 6493992586751244533782) (lf 10256777044239291965446)) (node (lf 136902151184567) (lf 86871887822876) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810643) (lf 900814491930394668) (lf 1810643) (lf 1810643)) (node (lf 991289) (lf 1062934733740933134) (lf 991289) (lf 991289))) (node (node (lf 1843393) (lf 95668451393582) (lf 7674728336952530599984) (lf 1843393)) (node (lf 864796144030826654) (lf 7822338307344378200092) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990885) (lf 9298276001523035996206) (lf 1990885) (lf 1990885)) (node (lf 3162391) (lf 138000521019440) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 936856485035114564) (lf 1335431)) (node (lf 1026915284114751620) (lf 954868679756505152) (lf 9076861041537218084932) (lf 1026915284114751620)) (node (lf 97926681115943860034904130) (lf 1134992876461064220) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 9298167918430513791028) (lf 7315693605) (lf 7315693605))) (node (node (lf 900799099506311300) (lf 3539291) (lf 8560081958509419560968) (lf 900799099506311300)) (node (lf 91277957943850287122169894) (lf 5829873768000938803216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827885064449117683724) (lf 963857190132301854) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676909) (lf 9298122893429356281928) (lf 15906676909) (lf 15906676909))) (node (node (lf 79724190736521) (lf 963849490866135056) (lf 6493992582353198022670) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 810727106220032016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852433429) (lf 123159530176596) (lf 7852433429) (lf 7852433429)) (node (lf 139104664461525) (lf 1130537656016338952) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1515671) (lf 15033983072) (lf 8560036937906308562980) (lf 1515671)) (node (lf 2056383) (lf 6420241642551826022428) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 1135001672554086444) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703836) (lf 747682760361295894) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 130852286480454) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 918844280247222339) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027664485213765386246) (lf 8264916051025648255006) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986815079) (lf 900819989488533558) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143965709) (lf 3244399) (lf 1107960283043250184) (lf 42333143965709)) (node (lf 8781505959783715618958) (lf 6641539514444890226704) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 11543756844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958119) (lf 9298276018015710412876) (lf 1958119) (lf 1958119))) (node (node (lf 14027202705) (lf 878296495806578716) (lf 8560117990604973473806) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 864770301748576272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667543) (lf 7895990184446622285868) (lf 7986667543) (lf 7986667543)) (node (lf 113038991888536552793096246) (lf 137998105100300) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10478164980977407000588) (lf 918828892922937388) (lf 882795691616272420) (lf 10478164980977407000588)) (node (lf 8389107757) (lf 8264925057125391384604) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 7379562416274619760686) (lf 1826911) (lf 1826911)) (node (lf 8120967233) (lf 1130500274499485732) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 1071984265065775208) (lf 1543577607)) (node (lf 59926403915789) (lf 1135019264605519939) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 7822230222052832739358) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 8265042170506912530496) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3539325) (lf 7674512144379207122956) (lf 1171471)) (node (lf 12953460881) (lf 123154966773776) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395921) (lf 123157382692916) (lf 53331750395921) (lf 53331750395921)) (node (lf 1071986469257216176) (lf 1117010363788755030) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10537312403) (lf 85770363232284) (lf 738671707447132180) (lf 10537312403)) (node (lf 35737953558581) (lf 9298113855443775946768) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120868937) (lf 7527136367765052981292) (lf 8120868937) (lf 8120868937)) (node (lf 8121147497) (lf 738675560569667598) (lf 8121147497) (lf 8121147497))) (node (node (lf 1302685) (lf 810743601377476654) (lf 882796791127900198) (lf 1302685)) (node (lf 4228309039) (lf 7527136358968959959068) (lf 4228309039) (lf 4228309039)) (node (lf 794717) (lf 7896161322331974303790) (lf 794717) (lf 794717)) (node (lf 3260681) (lf 1130517866820010022) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3457357) (lf 630578719320277000) (lf 1122313)) (node (lf 8707709976289488486564) (lf 1117015865977405536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 127557309112456) (lf 7896107270340352737310) (lf 127557309112456) (lf 127557309112456)) (node (lf 15906726059) (lf 9298122889031309770816) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745353871) (lf 13087408144) (lf 9002803818478277361676) (lf 11745353871)) (node (lf 29140480991253) (lf 7379481334988652527632) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 136352327729216) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 1130500272620437512) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642899) (lf 13087637548) (lf 7674584207470803320854) (lf 14429642899)) (node (lf 16711622837) (lf 7526983236581629083676) (lf 16711622837) (lf 16711622837)) (node (lf 1827027) (lf 9150503889449974857772) (lf 1827027) (lf 1827027)) (node (lf 136905775456441) (lf 738675560972320788) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 303139) (lf 918833285130903604) (lf 1071953475719970864) (lf 303139)) (node (lf 12953575609) (lf 9298077833243826683932) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 7379562419573154644020) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 1130531061630828592) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p33297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2040cc9115054e052c9539143075644948a5826d043d072e031805d033244540a586d92291052e040806300ba0a9c9539143224a452c0e5400b854a0204081806300b60764937916702960aa408084c90026008c0dc8199033e065c1a8834d06921f34159922d244e4104908876700150ace02d87cd056641248078f8d20721da426342b380b61f341d5800b05661d943b4920e8f9b081c32a823a898f081c15392a7203a3f141b6c6390956088428b82f91149002e081800b00020eac20186d9098a0db49169227239245b48f3921086db0db415944c584e20b821b6c78b0f5213d475342b3a42645bc9148207054e4a9c90d91cb039718e4951414ba2ce0444031819f23da052c3ac87790ed21dcc8fe9203240219541a8928a8297018c0889167054a02040a58351240613248ff87a909ea34420a5c4c923fe131c262819f23da3fdc7fa805b020607649378207032e008c0a4814b02020acc0e583f906da213c3e688af25224a3e31e8668a2cf4a3c8b3811100c6067c3bb91eca2cf459c947c2a903164a5a937c0ad056204028b3c5390222020403181990316459c93791f5252e0ad415884c5098e03ec950400d801a000494741cb8b22072c1d552a384e2087a946c2a90475479e31f928ca3c71f3444a8564914b002400092a306d52086103823c8c8b48ec5fe80c117590ab6460884e854b0ca4088805f00c2018c02e805b054a446c8c382ad23090a96194811102260184031805d00b60a948a391fb23c20ab6154929a854b2084194811102060184031805d00b619148ef91d92266076415281010332067c009802322ca065c36c853900c2018c8ee805d2266131c2628fdb1fb2478c3bc82ad0b22150c28684ab0c6a479c3c4851f1a4112ae20892a4855b018403191dd23c61de420884ab055a13d421a42ad8102018403185170a4e49ac18291e6854b044403080630c8a476402e9133054a0ab40ec8fdb1fb20ca4081805b098a131c45281970292052c1d585910806072e0e585e503f52296030806300ba1914899882123be04448ec80fb055e4794040805b0332067c0bf916523ba4aa48cd8303114a4a62954c411040a015c01646458652016c1038645046d4a5e1039296a54b10ec27584388c8b0444031805d05124a9489b82ab0c8a45328a5c08100c6017402b8055224a4a9c88a4645840e0ca4040806300ba016c0cf913d047a196c32a914f22921da432286d722954a9e18188a4a54b018c08882a91fee3fd441091f5056a0acc15881d906520204081805b001200040cc819f22ce47b426284c701f64a840cb814902960eac2c881cb0bca12ac0fd83f9079216f428b85270eee4804182836f2547056c3f9884ca543067c8f6819922ce10448ff8ff71fea081c02d853902fe00b402b91a7060622948fe846f0c56195495085910a2614343078433095a1a02950c62b08de104425584330a2e1ddc93548a58016000431e87790c32229294fc7891a1912ce31884b308754a762d88590a4d70024000926a8fe723543f948bd91a622f27bdcf7b1ef21642946c6190606229633382150f8b4a4c45547398c72015c21b46458c8a003400586130cf6199c45487c5114a22f42f887390d6d21ae450886a90432084194805f00c2018c02d928d230a4a6e1038236a51b0204081806100c6016c0cc819f251a07640808023004a065c29c929723ba45943bb926f8a3a0024000926ea52f016c11b526b82b649ac2b2529391aa2062946c08100c2018c02e805b2266445489e8207047e147432c8655229a4a348a4528b8dd21d4a410c32900be0184031805d25264a5c94547d38fa6208294bd293022601840318199033e4a6c94b91e0a537067c0cc929301020184031805d252e44cc8b291dd055e14748f2928d25331b648f152978102018c02e805b040e0aac154914d222a44f428e928d252b4a148a440b1837202c2153c51d25190a8e15382a307554a4e088805f00c6461c08881132526018c8fd5293833e0664088808100c2018c02e805b226e47648f691670992081c28e91ff251a4a4694291fca51b003400086170c7a1de4946528f8c2e4a363339263084949be2b2926f1126235405f87f302ad4a2e88d82a923094a264608894a50f169c2cd8d96a50b195411e52838cb608f2940c0ff057949fe24480b082cf058c0b3802ca4fb16c4297527b90ce1f9646587e48feb23043fa48b9919622e293cc6e90e4949ae93587f291db232c47652778f261e9293ac8d510c920c646c8830a4cf499c63e81ef1711499e0f29266a4e721ac450881ea4e30f1492c526f801a0004210926d8aca2194935c8d5112549a642388d11005499e0ef8beaa4cb199c931c86511aa22aa930c2470571497e2f9874e91bb1f5c46e525d8cae1d3a92dc20904160eaa92cc2470505495e2448590a4ab1e4c1e886ad0f4d1f563ea87f10235494e42f880191b22002928c413082a164248ac917122a00b2927c2ed249b091c1e583aaa49706bc2d381c0a49318d421c524791a6208a922c7c5114a17c241dc8c7107520e64718838a487143429848d791b2235a42ec85d1017238c40548139146204a470c8e311c149062f888a911a622923ebc7d7100d48fe0d780bd038648f608d87ef900223643f7523ba47635fc05f8af6a47702f40618b52a47306c42e283db03a9) (ReplayFast.packedGroup 6 0x23e194823c811b0234000808ea6030d1411e52ff85f20dbe1fd836e887f1f8c42d8879047a4b948ea840b087d4bf63279184a5f706948b047678a36147c8e0876722c14be6400880ca5ef1f84450884525d944f689e8864a5eb07340b552f3806e4b0a971d2e323994bc6100864f045d4bbe32a8080a5db0fec167514f84020cc48a7808ca5d70a34116443f86a210fc8bf475388160804327822f08860ca429c8752a5c7470c971919d25d3018c04692e78fc6216c43c916ca5c7470c031808d0fc6216c43c92e523aa195410392e322fe0d4411e52e58816192c29d8442a5c7470c03192e1811a4b7e3f1885b10f2102c21fc53d087d4b5e15587cca3bf016c96b909500e601d48e1917f23be115c205853d088621dc45088b125bb1dd433352d788da4b5a948c64306621de4948888b25954b5e96b91c30c82016c960d2c101154b6e43788d325b31f6404552d7a38600cc8b081a50c82102c02d91b90ef247fc45488d310de110c29e819922fd22ce3f1885b1166199296ad27510e14b4e450882aa5a3160425c52cfa3c2218a966c0110036184c8e7861704f2470425b80d6a597184c33352c98cce4b1e8b586eb11514afe01992bea58b0a3c11652c38812188428d8424a5831f8c42d887922d54afe0cc9160a57b102c21f52bba352040c085912723920ad415891e9096e12a413f84cd078a173c0fd454d881621d421f454b8a9615fc2a652b98a1a152295bc6e90c6a183a95ac1a322c14ace28e8424a5634a849518174a493104492452af809a4ab60e391c8a5570ce494852a7806a00c487852a58816110c0b992a3864e21d2950c64b0a82110a94cd1ff00c64a5e458808b06b722843f0435986b20e641ad4755808a047c3aa529580ca028c007403f83fe00fa948c20124514a2e41387eb91961faa916c201045a453404552298c8601ac117522784020504198822f02ea4896414832791821fea192c32707220c9290dc5d10a89484e90792118f7a1edc69c520f9a621ec46995203840a013c10d472f890a133a394c72f0bee1ca246dc8db1067231c41952018dfa1bfc73b40af89aa13340578100906f218441b51ff8c82199a8f6c243054147a605380d2a3cf0fc41a951e590b622ca8f0c8d310de45aa8efc6410c864782109c1ff0076097c10951dd814e04023aac0a701ad1d463a885ff0ea908fe32d823e86930fb41a448eb882216a42d5843a90b323ac1c6886110b1239e19f88e710972344425424984fe0a1c12480d4a3b31d3c3a683510a8d472605380d4a32306e40d980d4a31f143c379518d90e2232646a88c8a3170824124802ca30f45ac447808ca30b018c6744333866608ba8b7c01f0c1d45b6327916b881611028b3c40b00de110a8b2c2070cb2183a8a7c22f229b491c3ec478988aa1e228a5c5cf099d421603880ac96bf045408b9084963b2d7c58e86fb16292d7e37e86ff16bd450e0448819903244f646a87daa26f22b4421c8cb108544ce332911b845a222e92388a8909f2284445483f91a620fa3c4c789109e022288ac6eb110933a62058441114b0224447c86f109f234c3ec47c9848e0ada3d2c8d1111d1e262058201104621bc117873708851d9e02a84388ebf003c40b88d30f85108e2048422887b102c21e46eb91a621ba2b5c57d0b1e12ea293c1ff0425131e3ca84c68a4b102430b845f0845131e3758590807f0c0c30c803f0429131630b84610ccd02b612380ad0201129639187a2893f06142e981dc81b3036400980dc8807137c08d436d8cee13fc372434d8e3e1c3c3074349848e0b4c15e4347893e15ac25243438b6e1e92153c7930f461e94374862f0c1d0a9610280490c6e0c6411042a380aa10d211bc7db0397003c3e487c6829718ac21941498c32084a040c207068608f2005c11300be018c02e800b2316446c04084c9231d0206005805f00c6016c03091850222461c02e911b055202043e6918d040e08ec32d875f23210206005805f00c6016c03091850222461c02e911b05521f34103823b046e196c8c887a91a6e0de43c5400b8222044c040810300c2018c02e805b0016451c8fd91e103b20aa4103926f0202008c2468149029648920a4c05b0f9a488481a90330d6213342e881970332067c1a6834922d648341d592a7080613148e1400b80c2018c02e800b2266052426491e482930184031800b0292072c3bb91dd068e1d848f441cb80c2018c005811123b20a94040810303960a8c030806300ba44cc0ec805b02020094009819922ca4a640308063254e0a9c8cd836d23bd0ace29285270b21072e03080630016072c151c19f23b9072e030806300ba002c899811123b2052407d819902fa45940e5929884db175c0fd41cb81020184031805b054e4a9c8ef92a923350526152808109ea33a2005c11100c6017402d8207001644dc0a4914d0556052e32c823a8293002c031805d02920d0c89e8349069a044489b820700b6052c3e69149047617cc136414b80ba018c1a1913d06923dbc7b6820703960a8a0a4c00b0566081c02d82370222018c02e800b226e0a940a4819f2279052602e8063040e016c94a865f06ba018c02e8f6f1eda081c040805b033244540a592a7047a33bc15191250bfe196c3c4814906260bda159c20700c6017402d819f227a1da4941914e84db018c02e8f6f1eda)) (q (ReplayFast.packedGroup 6 0x8f404f80f109aa1e1c385860f0d7a1a4437044d5840e16c43bd87430a62183c2c3812f0d2212fa268c4d10b021352254d1c3081603748e691d108b2112c254909523824674986806f0c9e194c0d081a723aa45fc8b0853b02820ce40ba87fb088b230443a8444a50b03bc3f3c8d30fcd22fe46588bea4ff097430e8499255947468e180dd237212a48ce8459212a449e99590f18c9e01bc29e92272569231635c882d10b62312428c0a101dd12a606e91cd08b2112c84a9319238105de47188510719037606e91cd02ee06a42544fc982821474020815a8953473425480dc9c73147c2b248cf84024baa3fec5cf0bcd12a60bb819f095246740bb805b22fe42548e1864f081614f4221886f11a61f6499247e98066022a254c17700b601ec03c912722fe42548e1853d0952042c8d486cf0daa06948e891cf22c2191c98b867b028221dc95288a101ce4c12254d17f212a14f497d8033095105de8e1817700ea467432791b900e645fc198840b00b649fa3b3c53d0ecd12a625480868fa317a48b544a98fc6216c43c92bc82ef42548e1805b02ee01ec8ce819922c209e6019931e82ef46e48e1805b22fe05dc13c81ab08f214f43b384a923391d9e20587d08953040c84a8011003601e4893810b020a46a487886cf038e035425484d08a83150419a92b084f345fc02d91c325c2425213bc3cd063d05de8bf90952372470c205805b0ece06ac29e87e9238645fc29e810300b6004400d865500f2449c0858105235243c40e380d501a609dc13c87fd119e47542a5834f066a21d471c88c104661fec6e880e702ed233e8e78fc90ef60d0c8e988958f36343a3fed1cf1f9219e43bb86290686474c3cd8ea48ecf45fc02d80210ffa467432a88cf0cf21d643b391d30ef6475419a93068ecf14f43b3856526222252467c62b0c52470498591d28ffb193c8a747e9a33a1f4632793290bdf0cc4978453780d6193491340dd81ba42548e68537035206748dc91c30fa245fc2f7853d00da11cc8e087e9256917be19483310bdd1f4699591b9020601b404f80170096011c8e091610fa21d6494a919d0a7a195411e83290ff91f46081809f008e458402591c1002e01b4205853d0fa2467419887e98eee1ff23e8c655047a19e4194861125c514de06e9095239a470c3f487590a6e1dfc3c091d523a614ec37387d10c96102c03692a110ee2284467873f06520ce42f7d19d040e4a1229bc19d0bdd14ce29985770a6d225e03792d28bdf470c8bf85ef0a7a46e423991c100da1d6499b919d0662225a99bc5ef238645fc29e8473238219c40368759040e08f41948897a56a1ff60a0851d02ea15943fe885b112d17be8bf91c30bde467494ad1b90662193c036840b24ff14f4221887511821fec0ba8141256917be32a8207047a45fc8e1853d0f8e2d148bf8655040e08f419485ee8f8f1d242a540f1882218ac21b843902c600b412680c701e249fa2f7c06d0816068c097812722c243c4893853d028200e40ba87f90ff6235446087c710ea4a542f78442a64f06a484a47e9a39a037484a81a9264d1f460d0917e81db193c03782010816028c14692950fa21f3c3e3885b1142235443c882b0fd2110c118816f01d94cd62088438a65312d42215327a3724ca43bb9326a66703bc3f58872a6534ca48dc53318b0e16042a2532fa3ce0fc41d082b6a65b4774893532b833a45fa41fc83f10454ca69948d0d23aa1dcc32991d30c5219e2994c7691a194c9e04e8ae0a6331954986c47326194b8e020851d028210940ba88630fef234c3fb40dda39a037497152e7866208ba96dc5870a89153620880510a994b4e97284b506654aee24284d286670804199486590ca147446a88930ad14ab633d868c887f071c06a41db828205d206ec0dd2385051e15487cc81bb040c0a381db005e00dc01992a7263a47048b091a9096e071c13c80dc828f018c21f91d5239e051c8ce86b722fe4afc8e78063028e4c7c8ce46b788160ce495092f1096b4b4c43b41db887e475403192db25c9051e21f91d50c96018c0a387cd25ae0a2498c91d110ee19ec45088c30d6d051e103806302063f247e391a90216044489390f1014e4b9443788d30fb24b9c0178037006647048b08411255a071c01684b50952051c2c881db25764772973c063011510fe97386d5235210fc8e1454d896e10da21fd2e7263a10fc2a6531d822243c401b80332382458425b92ac887f081c0318653087e022a973d1c3263a15368ce806125ce01842a691b9264b0694045803322c11536030854ca64717442c8454d811600142a692bf22fd153603083310a7a05d43fd88c10a994c86030931fa5b645b298ed1c3040e473c329840b00c608ec11e832906a245fc98e808b000a14f40ba87fb118221d498c84432352191c08591d1056a449a98ec28900c61f8c42d8879118a4c648d4810b224e0ad48e8867b2637191c35c5319a5ae474498bc64722d54ab6026810302164ab4893531583e633d21a7c06325c90d2e1a5834f07554c4e2f49184a62323043ef808ca617017c98553078c964c1a35bc7a90d6d4c3e3ed8086a61b18ac33c530b806e4b0c89e8086a613000c077431b8a560c6c395530780c6102c29e844310de21d446988c10fb21fec043800502e94c1646186b88ecf145c3b3530384020184199c64d0665) (ReplayFast.packedGroup 6 0x1d3298ec5b109a2121436384bea62f11448db531188a245f2986c8d9011d3f167e18fc50b21003e193800e8fa31f44211530b821e042487553098f86218a983d26325d54c1644592eaa6034bac30b804111564bee93a8424a38f15348e352f1891e139a8e8c06723a14bbe321822c909f213c45852eb8c2e1992973d16d096b12d492a422b859e20fc11552cd892a149295fc78d0dd21e2a95bd1d922d94ace3188436a54f1d5c374878ca54b15fc2c384cea5431234016512da66a18d4896529986521d5a945c0ef251608b2946c069247f45b4327828d23b321e48e0c82d04590aae15591618cb208ea878c45d08a246fa3c4c5750f11238e2e7872e917f22fc35c48d988ce11448e248d38ef21df23c4c579099d1d4e03787528c9b19343c440ed820e03b2468c65b23b1232e03692a4918f116c94c48a7877a48fa06ec64301b91fee32187fa8ecf01bc3b348a388224702450c45721e1227e02e91d0913b0184467489b88224ada35bc06f0d6d220620592a08bdf01bc2f7414983fe0522252c793094907060d781c083a706c40e941d78362075a3cec78f0f3908460ff8210842b07fc10a41c3835e070a0e2c1af038906f60d781bc837f06bc0df441f8812107a210c409084107560d881d484630804118422b840208aa221c40b088508b6100822c8f571e443d5486188c2458240ac86110292026430880890b7228c44047e390b61f8a3e7c8a10f9d21de450887690ff231c43f47f1918e1fc2423c8d1108d215646c88548f9723643e5487d91b221f242bc8e310ad212647188489113232c44447c391a61f0a2f8c8a70be115ce44f8572913322742b94857913215ca42ac89b0ae50e3642b838c90a721541c647cb90a60e32007c7cb001d1f0e3e1800e8f9f1f3c007526f80d24c5a92ac06f25e10d3e22c834ea31f1e548c742138c3e084a8b6c06f22d9127e0da849e86871e4c1a142a388220a8a259c4110965052e208814a810301ec040524f80f249ba0a6c1b702991bce3ca86f284a30824128423b840e08ea11cc2070471073e0d981ce844708141114221840a088210ec2050439087e102821e886b104421a443b882210ea340c7970d011e8e3c987a28f431e4c3d0479f8f261e7a17bc20b05ed086e102821a83bb06d40ee47a78f261e9a21bc411086d10ce208843286a301ec1a8522980f64bba0a3c079028d1ce62088738a44f16dc92a51d3a33646fc321877ca38701a4037911ca38312bc21b517f87420e6c1aa417b82f600b23bec46123a5023e3be819d011d08be3218201238208ba047d17f011e01b48e1428780ea081c946428185020e4c14352258af2134a8eac129020146e6035820103b64894914444188c211028cec6c30dc545860208440a267008c069454d8c62153288dc3f1249d201e403838d1146215a460c07510dd20b642d882c811f1df40d1808f03521df23fdc201251e0a3c88d4541890a12fa06ec201051e44ca047d16101ba470c32091b9011e46749539226811f470c06e91b908ae4584320840b0efa081c03a92a722fe050429e85410886475443a865b11821fec04781daa54f06743be5227a2fe14f491352838cfa183a8e9c041098a498c22051c19116199a1a8c20706a24a0a2a0c40b0a8146a69638664a12b1754466c485099921be10388cc8efb425406e846d04790c6e3be831a8883102430b92b2847b46a42208539212a037432f91c308fe102c3208063088621dc43788a111a622c43ec90f10fd2474c8b092a723fe131430891c10822015411e52a78fd2458406e87590eca475418d91c1252f00dc04551a9a35246e28e7c1d103f546a684a80dd0ef2110429c865f238611fc205864100c6110c8d4887710de470445088d311621f6433392cb011618448e7854d254d1106220819f252e45fa958d25307f94a5e06e865f238611fc94ac53d1a11477e2059294a35300dc94b84c4888342548dc91c300c611048bf92bf2561110684a91c300c6037432f847f088246a43b3853d233a477c6e882a9259910962048424a5c3080411752d38402190c97351df85120374320840b212a018c221886f11a61f64046808b0206001495392a523be0744073932ca59b0aac26852c5820a022211fc07b040e0d4411f51df820611048d480dd259a477a95fc7e310b621e406e92b58c8245aa958d2bf01154a5629e8442a3cb080496251d18c86233a8e6c6170c7a1992893c1110111110622091c2a1e318543b591fe9f8f1904963431b8dd218d418d48cd8cb64c02220d09500c6037422d86410816233422048d5a3ca1f8a466c0dd08b6190443b886f1142234c45887d90116023498e91cf116f184c33247e1810a09743f082cd11422112411c82311a61cfe3ec808489534c2404244458216021221cc06b244d0ce62d88530847b14ac21c40dda39a470c205823d00b612a43ac80dd212a01cc03a917f233a193c39f91b90efe1e048ea91d30a7a0ce4222473f81ba22dc84a44458dce1cfc22288cc916f08f403a919d00e645fc87891c281bb470c22c80dc89ab235445b423da386037411e8459264d08f625491c301ba111c22c844b212a4704025823d0272027a11ed1cd01ba116484a91b909aa195411e44d5a372473406e844b2382111c22c90951f8e03c411ed127233903c6208862b009610e421b82070476))) (q (q (ReplayFast.packedGroup 6 0x23048d9417182e2067488b911d014a449432791c3088e14f42218879105a17bc3fb44e38bc213a2115c61d014600f412e80c524f6108a0b8c171014a111c047809d035206740d184e308e608ac46c88bf232a455c8cc810f0a3a14f48d048bf814a111c0ce822b035205c445f88d88457023c0b881a9033a466c8db917d234e019c198810f0455138e04e844709c62d1c45f853d232a043c56e44e3a33645ec22391a721da47120b8c17109c606a43bb912089c705c4052844722aa11cc271919b233201a40ce91750a7a4af443888750fe60c9c0d481a3232e455c7e4836103b5138e8aa817100ce0294223919f22da21cc43a8889064e02942398447011e06a48ae86d50bc2138c2498777237946865ac8789254a14ba8cfc777035246da070c64f0816019c10081410082072c07088caa2ab45540b8517ba38a1de48db515583521dd43bb91ba8d97124c2924171814a111c365847302e2447489291232386193c0ce91170a7a110c43a928922a9457e28e8564a2ab068c2b2851d222105c605286cb08e6111c0b8919b233201a40ce91750a7a4af443a92890346159428e915682e302943658447011e05c48af819d034645b443a928922aa14f48dc5155a2aa1474993515f814a111c8b68875064e019c239915d835206740d191b522f6457429e81da82e302943658473237e111c0b8808e948b121425c4171833a45f40d481a3236e457c19881708d97029422386cb223a44a48928a452386067488b853d088621e441692d30fed3d86944887491274b9429d88928d973d848cf919b00d2466c05284470c8245ac37588a92596468436584d09ec306a47b051798b5a1e7a877c7890ff93d86052844721de46ec8e2916d10ea0c9c033819d034646048b1853d1ec143be052819d088e023c87791b722f245b429e8875251246e62f08566a1df111c8dc88a921dd46e603392470dd64b4c8b6917c912721d494485668fef06a4890423180d64b4a0b8c14100821474993840900ce0804449889124ea072c3fb9247084a05c42f480e9046121964328860a36b45ec19891b4a3071ddc8d1484f821e213a8adc8a925d544b698291d0a1db43b48e85115915243c6375916ca1df111c74850eda48e43ca875c67d1135213e2f084e9109e19aa874c6c30dc1439688a84e6a19b18543b886669ebb00f49664e9d8c42109245fc069247e1d9c8d145eb81ba209c2f588be9d2f139c332848f1d2d1c1e025862b086d186e30d879b0e0d08ae8d3828d07f608aa522c6430c9e47122f6c28d251503c6329877f0cf1029607880a5008a06742f69117224a14f403681a3025e06a4888853722424474198864f03b64a8c22145ed8bda03c40528045033a023c09781a90a6e291474e8f5d11b13d8619881da9ebb01a429e92bd168a21e4087882d234617bc8ca4e9d9d3a17b2522c08f148a3a7636784d0948b46dc8be919b0662469c087828d16464cbc57f48d980d229148ba45ed8bda01d446c4e978c2210da748c7790cd517b60d485ec968f45d4033917d148b48fc8bb45ed81e202940ce81a3025e17b488b9111224244a488e91b9224910e629e84388bdb13442f69179236e456c8cb864f0a7a05045a288cb01ce1b0c6e845ed948a01945a3919b233e455c29e864102824af45a28875064e076c19488cb01ce1b0c2f64db590ea0c9c0ed4b4786624b9c8e2915f0ef24a448e391d2948b45f48aa918122ea1de4321916d0efa1bac8bd88a90a9a4b2c8c148d9814a0114097809e815702ac06a45ed9b6a05bc6e845d98a3a4c02078c08f21e20294022808f034606a446c862b266a03c421b453780ea027a197c653263d03c62d8808f11b24c5c0ce931109a24a9439786510d9e14c42c280f1264a1144197915f233614dc8e5422f840e1964410802d05e60532052c0a5033a023c878822f219a448c88b8495224a14f474881a3222214742ec8e968bbb4b5422145d98b6214bc2c384ba845f068c117808f014a43c40ce84d10f124a94297853f034617742ec853d0bda2d1408781090d9e43aa2f6c53d03ea178474e45d9a37e43bc2ec915e8bbb43948bd91550bb3125428e8e8e8a7f121425d422f811e067405281a903461344117810f021243ac87790e90a3301d4155422fa1e21464117853d168a02440fa85ed168d1466872918122fa45ec3208069007a4b3c966432f8a7a14fc8e540a5833a43b4866930d0096023c052931d225105ce3278438814b445c7ae8f6100964494205806d0a7a1904522844310e221d41939289225a17642ee81a30352444489081410072076c3bc817303960cbc2b280a503ae146498cc8150ae544b62b385630ede145c896529586f20d62876c04b263a43b2078c07501e24c62876c04b034643b43c492a50b9e1cbc21b84350c6a14c2879c8a90cd719ac2f48668a1db4c340ce808f09a208bc9958b478352068c874810901462d1c09c90ed252a45d2876c06922da21cc43c87eb105a03bc994828d23464b4c8d550e9a1ca43cc87490d721da46e6198853d23712d1e2f08b46845f06a40d1917d238a43bc8db915f00ca028c3bc8141007208bc8cd932b80ea17b632c86c3047508be100833125a608bc41285ed039549262959248a65346048bb91d122e94c9e2f08568a61b4c34025931d8c5610dc98e9334a64b194498fc6e90ef6) (ReplayFast.packedGroup 6 0x143499140a181da04bc8a9806503fe08340339207221e0a0401d82590146068c8b9814103524854181897d0141221e2d885408a6f010c31282b1060621b43e98214879f04ec91742b18a3a1092117d1150cc904c623087c281db0674076922a8253011404f40eda3260ac48a980ed221e01142a58129026214dc8f541318a7a01940228067240e0a34327822f246204c443c882d079d04c629e84430262112c2eed22f243e18ac451422f8c9e115c8ec84428253464c29e915300ca019c90384470bba48c4320844310f220b409488cf23d504a622391930a7a454c03285dd24621904221887124ea08bc9178471243e2184094422f8bba111c8c9853d22a6019c90384d9021e1b7c35f822e8bbb111c8c9853d22a60194033920708ea48bc08792bd10f213444168651079e47ac117c07509a208ec0d18289045d0f3e2f78886856303b48878045232601c404f8447056247ac035922b0a7a193c2218879105a17bc90a81a722e6050446581d123ba0a2411642b1a45601c4274923501da443c022809f088e029c8c9806720e641c4036853d0c8e110c438887724ea22c42ee923108e6447432a921f23ae08ec312804308460ac424780d723920f3c13f45dd80e2019c32f92eb0dbe448c90f41318a7a114422140ed81da454c09885dc8f87189429392730849177603880b300ce481c04f804b0092487c8eb828104b232cc28cc44b245504c6915919301da454c03881310a7a152c56e4131888e019c9038115245e448c23a81a32456487c918917300da14f401e86410bba1102076c5192326068c8b981410072068c8b98887012a026c2238067240e041c051806520e641c409891d70f8648c488e922b01da47aa3e1c77911fa43cc47c87c2a1e7111c879511d8caa18b488bc8210476088488d821e8ebf18e411045198a3204a23aac39b050514660d491930282019c90381070146019490a813123ae012404f80750ea904c601c80b3041a07fc12c83030502240c050c75f0421019e03391eb00ea028488e813d2246487c23091248143019c8f58519246a01d40509153245601a493788730fd604c488780a3225248bc08480ef05124a6c194819d222e464a894c06723d601d409e9123243e068c8b98131221e00e405091530a3248d4915926f10e249d422091258db248c2891c04b08e2027a098c0a122a6019c8f58519246a48ac937887124ea01d40d19173008a04c404f911d08ea11c49188861243d447603391eb01424472890c639043d445e050915300ce47ac28c9235245649bc43a8327034645cc0a080690a7a05d2007c141001e05d2143c273043d019e0ce91932456068c8b982870142454c033864f0cfe14f443a832703b60cc444351118cfe14f46dad1e310e926660d09192903b190c21cd29311564b72143c2312462115c9154231831a1b64917418d88a248aa094c1a322e502860948071034645cc0509231031a487c02082310092475c31281a9242a0c0c10a881d0fea3f2474b4231825201c404f8447046106360258473013d0286050888682f31dd43be40a1833a0a1c0d191730ef21df490f80710252012c04f922b0816111c0c6910f0072464c2a581410cfe01b429e843910e221d44cc91eb03960c9c15480a102f108c61189231028e1d568f5922b0873193c0d4819d034648548c9843922e50a1e31d8643050e47aa118d22b0c8236d20c6c0a7008a04a4038809f088e44448eb86190462487c208922b0c82199445486eb21e219fc8f59193040e0aa40c6929a846344448eb8071008a04a404f844704621d548f5863b050d444603880450252027c22380a704e6035c10f85f308520a1c90f823123d51d5602186190cca22ac93a92930846149c24782530ea936d66da86eb0cfe3a5e0ce91929b6b185c43188a910c247fc8b98779034e4852118c64325d622ac4549275248e21848b981a70336485411891929243190c896488783524852261c0610fd112f625e857909852216327806f051e4ada429c6a50dbd14fe29f84850aea1332428c64108a645ac43986eb111222a474b44e9856a45820c6c02d031a04020bcd29b02020ca40e8817882e34c1c7ae40a589d244942748171014a111c428912b0c8e067488b806d0a7a19fc43a832700ea068c0d491112242076c19483351042196c8974851881601d4223865910420ca40d1819d2222445c036853d03b60c9c43a867f0bd21904971912908e6448a33fc06d23bd13a60b884e900ea195411d826f8d861342117c069257a248443992a50fd6214411740a984de19fc05447d1807a12543e8484f9066214a3e8c4e7110e221493a86eb0fa113a68aa884f00d2023c0b880a5088e11dc0258db5021e4c2c8d584e90c8245ac43a86eb251222a496591ad0c6212dc21d8517033a159429e9176a2c701a49378291266536d68ba884f014a01a40b884d10cb201d422381a3033a20848b19181065214f46da92bca2eb029423b84d1109e05c432c8069014a111c320916b10e61fac025841100ea068c0ce823b051203bc05092a5045d4576176831ea2b7196c11d484f835245540528447011e47148d3917b109d455e127860ea2ab05c488ec07505561342872d0e522d543b6375915a968f16142c784ce91b314ac21d48bf8c82185c96447f78baa0772054c0a904a113a63bc87652346)) (q (ReplayFast.packedGroup 6 0x6c008922b08aa02343ed87d90fba1f7c94986eb10862224156916b059e0b4427385e90512094c247823906520d9c17c821b23ae23f4181910f22e6071c06d44e380ce4324077865920e641c411d8289059e21141ad84e3005e00d43f3515580ce43240859154a3030d6c458866aa2ab019c864805d2456116c3209186a1cb190422d80350cd31864896423181de08c436792308463454c03390c9046219a422d922a8cd3019c864805d22f6443c33491d7006a022a334c067219209cc027821f0c724a5c90f423180ce43248a9805d00ce43243ec86eb2456116c95a40ef81de48c491a90e50cd2475c30c863d0cca4394118910f00ce4324458835b00164554454517b806201749624669a3020d6c45890e5246a03bc918863d25d61994334921f0c2218543bc805722f546068728231221e019c86491810017002c0465181a1ca03bc918923522aa22a43ba928ea2fb014c18e88f8a2f7485491b9175863208828b0c0572669455637590e5246a03bc918863d226f45ac915512f806218f4089912d91660222872c067219203bc2369230846303bc9188067219211b4118922a90a3123c211443f91620d6c0464231a46a03bc918863d00ce43240318231020645ac8c28877005e00dc458921f087e48bc23f88508463019c8648063246a03bc918863d0462014490f8617235108c603390c900c648d4118915324de21e443b87e31162022c268843f81de48c403390c9006a00dc01991d7243e45cc31c84af087614ac45092368463029c03390c900c648d407792310c7a08c401a80370066475c90f9173038e10fc8f4848f095e09cc9179207022e4392118c067225a43220ecc63d235103be03390c903b2481c0778117245e044488790f1243e00dc9158231225b48d43238063258144768f08816a1e318ac237912a81df019c864922b08b248d491581d9240e03bc44291ea81df43c490f92352456191c03390c901de41cc8388079223a475c01a9184a23b015c88e512b80a2228a878d2352456191c03390c9113300dc8c247eb90fe22623f3d11d23ad1cfe32491e481df0764903923500ce43248a9805d0522042c39f86eb0fce03bc051910f21e248aa39fc7eb242a44a403390c903b2481c085805d0e7d44a603390c9005e00d401991d722e643ce3168e97862e08823f5c06721920764903810b246a1fac8878e97005e000c01a803723ae487c31690f30fb202342238469114648ba879c0672192042c148805d250943c6118926e9d2f076490392350522019c864810b00ba4bdc27147eb80ce43240ec9207021648d4148805d0062028c87984e380ce02148644315862a48aa202c6250845076603390c903b2443c01884050db248bc089846901121f7444484e28f87113c8b545dd8fc6022a254c1690645121e243868083b31b640ec440580ce4324030805d23d6051c8a942718a3a1f0a118c067219217742278051243d0766917923500ce432411881d923d6051c8a9810d031a02343ec86eb24de48aa0ecd23500ce4324030864903b2454c086829b045a209c41587eb06b612a20ecd2150246029c0c6922b246a192403390c900c245ac3b38879232620b40ec8077045a0a240804231880a48bc118923500ce4324138827323ae00d487891eb028e454c915810d1d2d43c603390c9245e08c4138827323ae00d4129923500c2192404580672192018401a87db0fb24a4c923852704224b8431182f9065248dc3c0838284e309c48788067219200bc01a821f23ad09c611882710c5219d433987a1224b33d468687bb1a1d09c603390c9224a09c48eb803521e344a487891eaa25348d403390c900c21924894915302460b84144922ca2531924030810d053602248a6822ca24b00bc915923500ce43240318647230a45ac081810d10f20b848a9882d0512051c11691eaa2471f6c93a82b0a22b08c490345198a32487a879d2850fb10c560338459219109c61388315043533a632380630062044c67445dd80ce43242238455089e177274bc05d1d2d43c60a386d909a13a5e452926e95bb123c8b592d50845266687891ea91fb00ec12c852691f318dc11048738086113410a87c523fd1f4689b866a879f15d42a440ed87964962050c1692485024e0bf814c80cf019c09780ec80cf21cc05091d70092443c04982210796019a049d22b079e48c422b8641012602848eb86390c6e487c91b88f9007a4b0c43186eb0cfe2662033c87300ce4964141922b079e48c422b80930142475c02480ed240e2b748f587d111f92b761cd83a100ea4a6c11d837106ae18040be918a8fa30a3466243cf812648ac05091d701da0f3c2258451243e48bc2788738879f03b447e80ed079e02848eb80490c5a0884439809324560814076810300ce04bc03483cb240e443c14180a30742092c8b192350ca219e43e8921f08224cd4307871d231d21ce049922b0142475c02480ed0206049c09d812f22a648bc887806908a221cc918897d8c5a087a439c64122d61f44439921f11124bc439c48f9a46248dc3b7929e812703b41e7922b11f203b404984470142475c0248067240e41cc83884d908ee44748f5928d11fb049c8a948f9888e11cc918864111fa454c034916b10ee22c447c48fd824e03b247cc0a123ae228433592370ef20a9490a40a181da049c0508e969197) (q (ReplayFast.packedGroup 6 0xd6c939c08b00c63cf2936cf3d089a13d44de44a58b660f342524db58a7636d4972525986320872924c0c3038548fe2ad855d169148de348869d0c1d48d620a85468a93174c3a481950a9148c61e985bb23be49dc384922a8327082410382b6831f063c0c9802ca45f170c3c881af0b362152916c50d0a5d0afe18e82bea4571a6c347860ea4531c44390860ea43f17fc2f9872aa42b1a8426043878b3647aa135c5870b021522132c26b070e0992903c4ef257547ae1de80bd038547962e185c518f9478e2da871523bf0f4c3d1519b8b76466a8e5c3b1058a472a8ebc6050e590afe31b822285770afc1cd82baa3a703dc36182d90579472e1218266a38f1a8425c517fa2fe0ae28e2c7b30f723aa28e1c703061946fe28a814ca37b0f2493b51bb8aee1522058c48d016146e6319821ea36f095418451b58c66087241ec81310790c2e1728361061546a634782a6a3431a242d1879ca3370f4c93b519989f61b0c07b84d2a32f1c5c3d15193891a03cc0585173844a1cc41ac42338466479a8a9c7cf0be11a4e34f86930c1d43ce1e890f2a26f160425f51158c624cd2887c84b101d43ce2d68e9c8a2314440a650c98a1a151a74ec6a324ed266635280cf050521663c8873d05ca2162452c3a104fd227e1cd827e90b321643d5488f87da0af2417c2e502ed20a618082688c23184424e481d876e167406187e782aa0712308c87f10091466298852d00aa4aca274c62d0439100e06080e7058e075c20187f11021111603084590c9e022c44784428883189447e43158a3a01049368424859f18b40c6c049043d051602e844481df23f408891428017002c0454067862a019c864814523ae00d4077818d053247ac03092d9059e48aa0fcccf503f2342a167c3150a310516077806721920514915845b08aa465c9184145a456019c864814522e600cc077818d05324c848f542798a423a720a2c279246203bc16780672192063414c91eb00c2014c8798441028a14643ec84e901151466077818d0532266213cc0672192146413c917300a645f418b92370442185431c921f006e1dbc463427981de063414c91eb00ce432403082788a3303bc0c6829923d6019c8648061242a110428c82cf031a019c864917d028a48dc3b88615118e13a601b8031243e443c05392a8859f063403b922b00ce4324167923108b61104077829923d613a403390c908b6018418b851984f245ca274c4e900ce43240c6922b059e48c422d801101de0a648f580610442184431c8637243e11ec91b803719b2022c46387db0dfe4bea274c0ef09920632220c0ef031a0a648f591930ece4852167c0ef031a0a648f5922b0c9e01dc8c9801100ce432403086510c5a088417c82cf242a17bc1988829055a0dac3ac86790d9a1b3c223922f240e045c8a742cf831a01dc8c980ef053247ac91580672192018436686cf245e481c08b82ce853301e427442318c861de4262418d831a110411891eb034a066490a91930ece48aa0c6c18d0a310a4e30c80350c8601743ed87d92526491c0a48215113e4bbc97082e5076e0a4c14c852982ee20bc133418d8a52443c8a980672192207491890f1245e04340c687e6903b2294294910f088208c48f580672192454c23691150fce040c085810d240e48bc0e384af01b2094c13991d7006a20740a447e7914a1f9a88ac529221e110402a915300ce432430886190c2a475c91b831d044609cc903810b0119229611891eb00ce43248a9805d0fb2491c89b92310c8622949709199222a485289bc7d90dd614a4887823123d643c4917818d22da48aa452c35b116208c48f580672192190c23692dc8a53110402a823123d6454c03390c90a5248c432188a5249248dc30a846d0ede45ec46a8666914b08c48f58067219214a4918864322a6111c8bd87d9248e01749709115114a485288ac23123d6110419881992325229611891eb00ce43248a985292462190c8bd835b1162466a294d15300ce43240828031046247ac02e922b0c9e116429488a5226d14a6220862b01de02cc02a9335086e14a488a86cd097d4456315844100aa121421b4e918066118c1584823809e087a220d17300ce43242209215046247ac019915300ba44542f48823245e043404287d906b6491c45888cf240e03bc03390c90d9e48c42358e90a33f0c0c1085115a22a48bc411d17301de1b443669207104648c288ad17300ce43242209215046247ac019915300ba03bc08680850fba0d6c42188b1222a481c36792310c8611ac3325115846247ac8a9828d25d9110603390c922e600cc11891eb222a48c4321846d09861f6c1ad92751162110490f919b8cca466630886190c2a475c91b805722e9458631c9160904708c48f58067219200cc8a9805d0216208c8e8518b86b6021288ac067219200cc8a9805d23160214045810b2229465e366922ea3171f64923823123d6019c864915300ba462c90388cf0c9e48aa8c5c6cf01dd461e02990f2a26f019c864805d088e44da8aac04d25e944a611d911b104141ce02884349133042c44c47e780ce023486444e78c3223f211cc63900ae10ea118d1530462481c077915524621b3411c922e89c70964567423984724854914919300ce4324085805d24560b3e03390c908aa44a496f80888473019c864810b01de196402e83fb09c6) (ReplayFast.packedGroup 6 0xe9c141858f036e15f40dc92a9098232d4366928a8d1b0fec658422b893208aa324c8bb10d6108a042c649053600bc042868d0cc6096c30f8527102e22f435c8f19009640aa35cc2890cf61ae43238f090096406a346c395074e0a0c144858f0afa105c260868d0fc219ec41f8eed24fe22d445e931b1e1120fe2be858f082e130402489b1127e3cb23f0cf1900923f3a346c61d005e096c2938817103622f445c868d127e3d42346c67b0d7249fc34646638cc6015c0258ef88cc73c140248fc0810b1924144829b005e198c4d880850c3e149c40b881b117a210c166828902223d4433d86b90d1b191c79e46638c920a2414d81b703724aa433181111ea220fc33d8f3d0c8e018c35c916b10ee230a331c053037206dc9548289005e198c34687e1107f3ce42278f3c8d1b06e40db92a90d1a0222331c1b9036e4aa4331468d8fb61f7493a8843059a0974345cf391e4e1874748466380c63cf481f825d059a210426a927f20350216017858f0b0a15f42c589b11e5a0444166884506b602140318fc48c930a6c1ca83a70506198c4d889c113ba20fc3458ef902221a343248fba8d1b198c4ee868b107e3be40888395074e0a0c4d8868c91ab210c1fd82d08d1b08ec4828ace8d17187c41f89dd072a0e9c141829b0cc6270433d89b1037206d4109881b1172210c3468fd5092e1a2c7868f7b1de11a2e41f8395074e0a0c14d8663138219ec4d8861f0426206c45c88430d16044416881111362163c2c284cd072a0e9c14184fb0f622bea41fc395074e0a0c14d8663138226c41ca83a7050606e40da883f195a3cbc148823b1e4a195446a810093bb0e541d382830536198c4e089b113ba3cb430f804b0cf600bc293881b11721a34945912f1e4a0a44656512f837206d496449dd8afa163c14d804b09820e541d382830cc6270433d89b1037206d44ee861f0426206c45c884324fe1a349458fd525923da27eac291020e0b324eec04b127e3f024e8c09715dd27064d8858f0afa3d447e789c11e32012c260893f205527067a8802f02222b3c109881b103e1f941ad8f510222270409681451ef127067a89053092e001e06280070109198e1ca83a70506163c0db857d03724aa4260866320563d44467c49904ba32d2331c57d0b1e06e40db92a909820a6c0248395074e0a0c33d88cf1e723bb430e86631e5e08ec32a8f3d1e8e113c03181d8919f0974467893f893232d2482c65511ab13ec36f48cf84ba3c14088883f1faa08ec32a901b2046018c22d8613225e32cc5678507203d20fe1478cac8c930a3c3248061059a20fc11648c591aa002a331c28f0c920184462822c85370e541d38283259a198c1ca83a7050606dc1ce857d03720a6c46789b11382478415e82b9040e00b42089285251624147a8926d1e8e49dc4ee89d70f521eb43cd8f5713a21dec7a94905836624fc05f812d12094a167a692851f9947862c78585251e4784266528f8b1e161426b51e1837206d47bdc4fb020126c68f0928f1e99233e14d8663072a0e9c141858f036e0e742be81b9097e1304208802d040e0ae44678f7b1362478496c8f4ca3c3096412e8fcc9ef73dec148828d1fd13dee2c785850afa162c7b1828f1ef5233e0dc81b5119d0a6e3318395074e0a0c2c781b7073a15f40dc81b520023cc48028fbd23c2097c25f84c1082200b410382b91fa626c414d8f65119f13c40804663872a0e9c141858f036e15f40dc866320023cc44678fbd04be478496a84c0a3c33ef412f81b70372270424c92d51fe1233e1ca83a705064b32331c395074e0a0c966839d072a0e9c141866323c20adc467858f036e15f40dc92d904ba4b4c4d8802d082213044e084991faa0a347b452d99e5e3c94796828d04b626c2969c8cf04ba0e541d3828312f54b360db81b9259947864678395074e0a0c331858f0afa132425f84c9036e06e4969825d13824a2c24b841125523f74819802d011e193c03785fb042610dc40b844723c14b4e26481b703724b4c796825b13824a2c96ac41112f600b2969c4c9036e06e410292a9005a4a2c4c952cfa29a0222966c21f040a17e401649c1836e06e44df89c100594a2e945849709263ce2945cf430932407a467c395074e0a0c0db81b91e9a233c01682051f9a09644bd48cf872a0e9c14186631fca3d342c7857d08221304813903b007a193c037928b1f9a096431289c10a4e125440b904f248e233c2648f76a59304ac0804663836e06e4103802d0bf2198c7a69285043e3f32962c465257719048c2529f8d9a416a942c25912fd198e2be858f08221304942825b0c3e27043318f391e7a010c94f8f470c821134951c43902914a7e2be858f0822130412d89c10cc63ce424986cd1e85198e0d9825b127e104401d8499092e02fc80f866325231b34811466384b62414208901b0c3e19040a4881b2526142442188ab13960b443df8662a50b17e4208928504ba270424c821f1f814a1610f8f2ca4db0e541d382831e9a197c7988f510dbe49b47a88f4d0c260e541d382831e6206dc1ce81b91e5e0ae414789b104b63cb49548f391e7a01bc22680dc936306dc0dc89b1135e00b2936c613036e06e4103802d08223ce4942926d251f096c7965285837206dc31e8207250a00b4945c5f9043d4a160dc81b725523ce401780491dda1194332927b9162))))) (q (q (q (ReplayFast.packedGroup 6 0x3e840db81b90352069477e8f8300be05040fe802d08223fd423e856b8a7a29220fecf311dfa00c41d38395036608140fe820704fa3f4c261893b12f623c42b5406b9e6202647fe800708721ae40cf8fa1074e06dc1ca81b30b0a06e491a802d040a07f4103827d1f7a3f4c01d806b0352069477e8f83001624ec4bd88f1028215ae3ed80b9039510e604c8ffd1e6215ac7e9886f201210e422b8ff4887310dc21c84e48d73111c23084671fe23fe431881448ad715ac23684611dfa1a2e0258ff08ad7190c21b8f3125ba10e601788ab116249d41ad843900163bf21a2c3450e9d139631f87650ccd10e602580471fe221847c144378c2e18647f880571f7900fe02b80551f7a00fc7c14145895a10da04ccf310b1e06dc2be81b90132051401684111fe208747fc84bb092a3fe42c2857d0bce178452c43678e2a1e8a0a2cff5000e051422886d31ff105160a28efd1e6208141ca83a704fa163c0d9857d12f624ec4c680c308e611d425d899084bf081c7e9806f0c9e06dc0da92470dd619fc2218fa10a72065c1949254828b3cc41028fbd0076081c7e98395074e09f400381b300c225ec49d8145017a111c04487d90dd645b47fa4099800e1b4c04c421186f2101a04cc2111fe2026477e8463002e00640038f311ff215ac24a825f0d8e0d9c8028ff9072a16142be86770bce178475e8eb90f521eb480491a91d750d9e7fc85850afa179c2f08e9285371ea474a425f8b1e161432884cc8133001c1088098826317f435740999fe201240238f83072a0e9c13e8f31036615f42c5851d0a5e1b4c7fc856b092a11740988bf71d1e02f404c8b4c843b1b4c0034211800e3cc41d3839500ae09f4108804b1dfa111c2378ff91fea33a436390048423012c77e86d31ff2044c234808d0fba22247fc81b30b0a15f42f085e717e235cc06184e4828b16142be86d30bce3fe42f084691a15001e14d800720023cc40a28ff100963bf410884591fe908460258efd00ae3ef401787e1042505160038f3120020a6c017861d028a097c7de804900a63bf47c184631d2221b43f1800a828b15f42c784170982001c798900109320a6c1ca83a7050605140298f83082e1a2a0a2c57d0b1e105c26080071e62400424c829b005e0e541d3828302623bf47de84990c3a084c40f886b08c6108a098cfbd008e3e0c098830303523fba098c39507462112003c29b005e0e541d382830b1e15f40038f4d028a130481382111e2a012402389b11f9a3e5410e809906ce413c23a905b0a3a04c21b3c115092a2bba10ed03b043a3ddc1b3904f092a11246b64367836604ac2258aed174602fc6b6421da076041c10e844b02762bb210ec0df168d08460038395074e0a0c14d8145204e3d34017811104223f34029821d20b64b1481d421da04e118c81382111f9a18b47ca84390fb61f643ef92750dd60ab413c906d207645b47f28655043a496441082f9202a0ca41fd83668423110440f835b0016113c81d41459e9a015c02589b11e2a051410844398016116481d4211a0761164659414580963c5408880571f9a01547ca802f085a10ac04287db0fb24a4c37585270422139c8cf862305f2416c80a906d20761e041a7872b0dd241c2042c4470119001e14d8395074e0a0c2c7857d010a001c0a2825d0d72012c260881b0132233c3318439203e4a2c08a8aee887311d481184392035206e2c5857d0096011c297858f098201240a2825d103612646bc88b511663e2a45ac1b3174a0e541d18155108b352c420c1a9063d206e025825d0cc6206c80f928b022a274240dd01b252210e630f864108ae10e235cc395074e0a0c14d8085000e05144228f090d721264331861f04264a4c45586cd1e22190422b86648d73001c042829b072a0e9c1418145108a2104784825d005e22cc331821310361f9435c80c58146041c06248b38b1e15f420b844b098235b2420c29b010a001c1ca83a705060514422858f0afa22cc20b849909822102459c4470cc63c1430f846f1e223c2432084398872084a420c447053602140038395074e0a0c0a2884504ba1324778810704562104577484584ba0e541d382830b1e16142be84bf1e1a125c2f385e11af921060d98ba5072a0e8c3318f05041a0154779842b1af205546a581f5063e0dfc6be855d1afd1ae62648ef0828b00bc2c7857d1dda012c024804709823ce44d88f2d028a3d1c366928b1e4e3ce4345c57d0b1614bc28e8d78828b18740a4929311563cf422686410cc9001e0038f3d000e021414d81451e4a1164017810b00c602243ed927525261a2c796861f0d711a2e0db81b92552014c3454145805e05142648f4308aa461432782991e5d1ae64d885271e59051608b84c91e85001e042829b005e044400386b9028a210442284c91ee52116031861308b61904896484180c604440178841108a408c02b8fcb0426462c40f48458222113c11548418c26116c32088b322f50516017903710821f6c26481451ed92106309858f036e16142be858b037249d494982131f8a4aa480d849908ca108a41fd14d22f51f8640f835b00151ae637280078d72021414d861f11fa207c1ad881b0fca044412e802f000e00bc24b861f11fa207c1ad86cd0016116481946b984ba02141ca83a70506163c2be86b90d9a12fc047849719691ae612e8085072a) (ReplayFast.packedGroup 6 0xa3c78c82cd1e1a114c35b81711e423c1432b84450cfa226c78e8615045d111637282cd801605cc77880791df63bf405b8eed04b20a3c27342599de23bf403c8efb00b63c24327822d104e210c2228f1500220964166417382e63c22271c35306623302222c25d05990966129825882e7037c2c78585099e002c0b98efb00f63bdc29e85850b16151c7768efd016e0e9c1ca844505223c6436482831e2a097427d8af2888b002c0b98efb00f63bdc2c2858b0a8e037c1d3839d088a0af4364853d1dda3bf405b83a7072a0a0c78a825d15e61b342838f1108ae35c212cc25923723be2222c58501be163c26b800b00f63bdc29e85850b16151c05b8b030d9a3c4422b84f71ba105ce0058efd0c9e3bb405180b700b617b205bc44502e602dc083810b1dd902de0b9800b016e3bb4792807900ee3cf47978f2b09c63cd42f7c4590ecd138e0c981578066069479340b782e611140888ef1088a04440b9800b1e1201e477d864f0402102c03b8ef7022a3c3402d8011074e0e540d985850b1614f42a384e3034a3bcc0a080390bde209441587f3039621dc05a80b70886055c5d484470896145c14191151e0917be39f84e789923c62271c445022205cc77b853d1df6193c08a8f0d0016016c1d3839503660e741d18f0106a60cc42f78bd5105602f405f88771aa639042218283089612b47824173888a002c039807500e2138c273853d0352068c33181071ece3d8c0b98f588cc73cd479781731e4d139e79e81071ed9138e79581071eb5111600583a70b0a0e742c58f31088a3d940828efd00e601d47d082b71fea151c29e81a91fa63e841ce83a3036a3fbc1a9833118d2039c6db444580e201e403b8efd1fea3f4c7d0821d8062064e29e8444807f064c230803e8327406c22b9022807f112c81b400b800e002c45a803f028b18c40258471028900fe45a800b007e0e9c1ca839d043a0814103827d12f6138c12c8193225e132415c4193840e3cbc1ce81931209138e0d9893b040a3cb406180bd132213c447d421d872a0e9c00584e3009209f410e88b5007e198c023802f036604ec4208f271f0e09642738461159e2e2c40f80bf10d61012420c58b0afa011c29780491082233c230851d0136341a420c39503660e8c65b8b8b02aa21046574663808e012403f81b30afa162c3318f2d1efe04ec297851d196e2e5405e8ada89c706dc0dc84e30059222629e8a6889c722d400584e3027623fa271c8b50016040c52c44558352101a10ec00b043a2634271421d843a3d1c01f83a7072a081400b827d1f96096422a44e389c6222445a44e3843a408c7a388b5001606cc2be858b149204ac81b84e3034614bc7c8844b0a3a2e5468380bf09d6344a271c21d1e8e002c01f83a7036e0e540dc88ff005a012413e84e31f9529261d3839d057a292252cc4f5013d292645a800b0b1e161489784d6843b087445a4a3d8c824baa467c8cf1e7127761bc818b0e920d5a4e8cf73051a3f824e0cfbb23a23f2a49fc58f0b0a24fa4c6c1b703721044025802c927f1b1c26949059e4a0a344c048fd96822aac0618aec91e31b0c15c48cf84b23f0245ac58f0b0a133c00581b90b1e16140da8127116923161028049005922d608086b98d86133222ac1b7037225ec4bf802c88431b0c08040ef81121f6c93a9313084502e60aa8cda801700fc45a8007001602e42c785850d8e133205cc58f036e06cc2be81b91e8e3c44825903700621ae422a840b00c6231407782591f96081495484bb08f6408c5f68a3d148202e401680531f224c3c93a81cb02a61082077cf471e22412c81b86b9118a018c22a80310b1e06dc0d9857d037203bc7e58205255212ec23d902317da35b4520802d00a6085c7c88e0f02aa021c89e842081df018c22a803101dd23160318455006206dc0dc849520464aa47e580efa62603ba461c7090de522f6044914d0e7d22ee38487a2916b002c10e903700160874788888920be191c01f8f47022200c422c9184916700c401b8f3891131b24003484588c6116480d400b801611b400584571e11206e0618ae68fc3406c2728fc08fbb4aec80d47658c0a1aba35cc11702223d0a345cf2d1e7a139603190e481bb163c2c284cc813301bc06e400b807e06dc0dc809900163bb478292a91df2139c94988ab0eea19aa005c77509ca002c79c453780622312272c1b703724aa40058f2d006a49ec335400ba30200c40054099807e1dd404c44418882196432b8fec888341d432d8fe884bf018c22140998c2e06dc0d9825f0cce1df445588b124ea4a4c1ad80991dda3bcc01e8441084a4b0c77c85171e3a014c18e816a84bf190433588b106b63c2404cc037001649ca035c67d22c900fe0038f3101323ff40358fef0ef2097c77e803108da002c3ed835b24ea4a4c458803f08223fc47fa84398c82131201fc779007e3fc430b92c30462131427290071fa618ec31e90090c5e1ba41039283200900fe0db81b9255200fc7de802d0c32081c33386431fa5097e04c8ffd00d63fbc3bc8007087214dc10282071f7a3f4c30c86430cce22a412f8ff48a6f02647fe806b1fde001c21c85370ef206dc0dc802d08223fc47fa8617034606747c18fa10a7a0c5229bc04b0092011c7f88fbd0a6e3e0a21cc4610d161ae20fec41108f901ae03580991ffa001c21c86b9033e)) (q (ReplayFast.packedGroup 6 0x1f478a903b0816054c7f2820101c2409c02d8123209e040c2578f4d014606a40d190151f2a14f4198800e80fb054c0b6814701be01fc03e4153825a051c03a813f905640ea096c0e1204e051c0088123209e0e9c1ca812d027e04d48008283196644844d8412d828e04b403c8f7702a63c5407090270246413c2578f4d020a2b5a096c1531e2a038481381470246413c7f281931eee04b403b84af20763ecc10e8f4c83273f940a98f1501c2409c091904f2076193c0c984af1e9a00c408291848327048c827813f026a40047a6883f1139054e0da814700b6048c82785850b1601c403a807302763ddc7f2903b1f66151c327853d0cfe31fc5a2887901ce4702070c147032601d478a803701c2400403c8f77021640ec0a9805b0246413c04487d90dd649bc834822d0c824a7a116c147032640ec03c8f7702a60384800807511323c520c9c0e102a6051c1168f15006e40047f28f152076016c32781931f6601dc7bb810b259e2272116cfe501c240040a98147074e16141ce858b00e201cc7bb82b720763ecc2a3828d0a7a3742070c153028e048c82785850b1604fc1168f1500e201d40398f771fca40ec7d985470c9e14f433f8b4510e20384154c1a31f2908b61168fe502a6051c03d8fb3207616142c5853d0a8e3422116c03702a6051c02d822d202a022c3ed87d906b649d492386eb116240ec9798333046241b4838905b0ca61ba43bd8752845b054c20b857d0b1606947ca852f03ff14746834153889640ea0a3c14720b6054c8138461055e3d340a3905b000e08b40a9902703fe0aa47bb80a30c2e00f4204857d0b1e13041d383950366101478a810511fa2aac489828500a6085c7ca8b1102aa0544212805d261110160ff8153204e15f42c782af09823d341d383950366162c02380490a5e3e54142851d17de3a3c0618d6e855306e40da82a883ff054c813822d055e001c0a3905b037206d40ff82a9820240ec1548641089a3f94037840483ff054c813814720b63ddc0ff844d207507fe11682af1e9a06dc0dc8915020a027c78a4153845a0abc7a6814720b60e9c0db8395036606e420892a9050a054c016903b08ae24544a780bd1375054e0dc81b725523f3402580551e2a3e542b584312076051c82d82af1e9a00ec0ff822d000e06cc205864108b6018c2028f77014604148bd8aab16861f6c0a981ca880b06e40da84048ad706e40db92a9028e416c0258f15074e0abc1ca8285045a001c7a681b3036a40ec320845b00c623f40828f77080b040414482a922d647647f2422d845a0abe091904f026a40ec0a3905b0246413c25790270c2e06cc0dc856b0f860abc24785dd01a6094c1398fcd0086101443687d30a4d17763e18123209e12bc8138617005e01142118f1510da018c2ee42af8c82048c82784af204e185c0d981b901aa03640178045009e094c78a8fcd00c6149c1578816895f014425747c38246413c22d844d1e2a409c02284af895e46422b5c14720b6048c827882d095e409c2268123209e20b42579027091e051c82d83a7072a06cc2c2858b03721f0c78a804501a6067413f8fb30a8e15ac46247c38c2e190401b87c3084520b61d38395036606e406a80d9009e09fa3e1c06310c60abe37587c2845b001c091813f209d051e091904f10d6051c1578f14828f048c827886b21e2409c0da8037028e3f94030903b089e193c8b68c29230a21e4081882d045a0a2407391dd1eed051e1038123209e21ac87890272076051c2278135074e06dc1ca81b30372263c016804f04fe13bc06c486b8246413c36c80069057116478a41478b1e16140a392d709ad0abe09981288247163c2c284d90246133a155c6250086450c293412385563d3443590010246136415780791fca40ec26c886b20020aac7a68123055e01c478a882b1f9a00d403b81931f650abe2c78585037206d4157810090d720ac1558f4d09b20e9c1ca82c304fe04842c781b30afa06e406c80d300a212e2415c2ab1e9a13642c781b70afa06e4027882b1fca21ac46792a9204e12e48c8903b020622d408f8f15006e4bf2467c4d90b1e161426782ab1e9a013c0d981b9119e4004091827301a5233e0388f1510563f9481d886b022e4ba2435c451207520ae26c858f0b0a20ac03c84ce905713642c78585099e0aac7a681b9009e13642be858f036e4aa425c812123210aae26c80b3119e3ddc415886b1fca01e4003807905560372415c82b08d23c52435c82b1e2a0184018811310d60222415c8cf1eee13642c780b30b0a01c44158007055f0abc266417188be05c2462c1b703722312467c0df116b13645a3489b862e14c2435c7d90dd645b481d48418b96075a415c1b9036a01c48ea8006904f44847e6482599fa207e69987b51a5d1a2e3318b3916d61ed45b746638cc62cfc3df8b728cc71edc3d98b3a8bdb40fc7da81931fd1139e7fe845b1fe9114e42f83fc888b48ec55a42cd859a111408281091e191116776810d1e850b367788f2502263dc212cc1b3045f06d40fd42138d163d1a0b9c00b00223bf40b98ef100f208bc1ca83a704b20a0c78a8eed04ba3c2477d80771dee16142c581b5184225f477c8213102e491c92a816f0a8e32e212cc22f0b1e161436386d3099908be00581731de23c2403c8efb0c9e01dc77b8eed1dfa02dc00f8f1104b2) (ReplayFast.packedGroup 6 0x49d4116901b028e3f0408b84e48197013c008807f0b1e16142be858b04a6032c0ec929302923f1495d810b022e3d7c264823c83b3064c3ed88710112042c08b92b51eda13248194193837206d4031806100ba3f647b682b502010236027804d00a206cc06c810303261f6c04641938fc249d495d88611f15054e00381b303723fd4031864102a6064c04487db06b649d494988b103b20a4c06d84370cc90a4e24784b1096e3fe42928ff083b3001c129827b02923ef20c9c1b30372064a0a9c063000e06cc0dc810302a600bc01b80d5096e3fc20a9c103000e06cc0dc815301aa010c069848f096e3fe4129827b1fe214947de886d02af1f4c0a44153820619040d9804f1f7a055c0288ff1086e190456e40038062001c001810302a63fd4802806303b2163c2c280430999076621b81d882af0364129829282a7040c00381b3022e054c031864102ae414c258804301b200bc02782531f9e0a4e88e814882af190400381b302ae051c8c880d9005e014402782531f82186495141578c82018c96391cc82a7001c0d9903f206612c402184af01b200bc027901b04a63f0c8e687c50291000e0188157040e054c00192bb207e18f4149843f23990a4e00381b70372406c2088051005a06b402d86688427051c0d981b90426035406d812504f6023a0a3c4b1096e407a001c207000e06dc0dc8001005e000c01b803500660a4c0d69163042601e401684110fc23e1c13d82bf028e40b20d6c58f036616142be858b03723f140d6901a852706cc0dc902b035a3f3a109c1b303723da40d68f5e82a700c400381b30372054c0c9c02f0525055e0188007036606e40ab864303263fd41099185052700dc01a8ff11f7a06b625b827b01b5064e0ab86430062064c81f81ad042700bc8c241ad83263bac03080b3000e06b40d981b901ba12c402180db024a09ec7bc8fcf006a0a4c04441938c86018414785eb0e7d055e01880071fb213940518fba828f18540ec4031801602dc02d814700f201dc0ab819304260aa47978fd91f3e00c432080890fb20abe375867e8553002c0a3807902ae064c109807700b602dc32182af116600c40198f311e7a3cac1548f511e4e02648a786151e6a0c6c7a942af8c86002c02d80b701121f6492392ef055e0a3c8c28ff4855f002c03c80770bd9084e005805b016e3ff47a38fe120be00c445e4157800e19f4005814700ee01e402d80b70d920abc0ab800b003e008405b807f000e06cc91b860f0c6218cc34f847b0326084c5c88cb301863412157c0070d92195c15790371e7a3f647d39033208e00c423592cf25550abe1548031055e11647f08faf0d6e419a157c45b01121f641ad86eb116219ac1578f9f1f5619347dc42af8c7619fa154cf471e563cbc7ab845b0d6d055e00386c90016051c03b807900b602dc15782a900623d1c7958f2f08b619048a781571e690aa605b800b00b6051c03c8077000e1b2415782a908b24bf47f042afa06e3cf47ec8fa7206600c423580890fb20d6c92388b1255619ac823876b0dd2410a154c64108b602dc8c2422d8c2e108a10ed0eb20c5064e22c846d206d051e0a3928e82a7139c7fa8ffd200a18f48c24147968e04fe3648006826b3f741468f708147013c051412380ae003a070c631082211b4103858f036e16142be858b037201540168fc500f619047ce853d0cfe21d494480e1222a10ec256847e81c3145c29585650ede3f42051c63304f6087a01dc1b30372002c01d9190810704bc048800a808f11dc04f40438962464201dc6a501a5003e13a91b8800f003c091904f01063c5481d847520b6190401d9027000e3f3431284470086218c93a86eb115619fc8ff8fb30ef2068480a4043801e048c82780831e2a40ec23a905b0076409c0038fcd0c4a010c22381b70366109415885171f2a011c0b581a705f240543bc8872810740ec031803b204e001c7e68043001e111c045800f00fe00ec23e903b204e001c7e686250086111c1ca857d0fb61f6493a86eb25e610941a7906d0a2e41c431486e90ef604d2003c123209e020c008804f000e003c024803b0db211f2041c0a322fa003c223808320b6048c827903b08ea3c5403180a31f2a00ec813851d01c2162c2be852f0c5a0e541108319202a04b483886e9026b49dc392412d8ed236d2070c7590ef636d403340a38246413c007808320b611d478a903b00c600ec8138037088e06cc0dc906d25e621b43f1808702061b6427f80d5016d020e102803b204e003c0db85850afa162c0dc80831e2a40ec070906d0a5a146c0518095033600b47d992351111028e070906d0ede00ec813903b0c82028a070c0831e2a40ec320803b204e0a9480a877922fa028e3be8f94810700ec03f865f08fa003a03ec63722e900ee091904f00763d3409a84ae8077048c827800f08e23c54018903b00c611bc82d8641088e4b02007c147025a003c7bb8071027d003e0968147001e3ecc039813e801f038481381470022048c827800f00763c5401a80311f9a3d3431c88a28077003c0709027028e0044091904f074e0e5403e8133027a3d34141803b104d01f600780a3025a03848138123209e040c04184af1e2a3d3401c82a8801f048c827807d1e2a003c09d80a382a640ec0b68fe50b0a0e741d1858b0352151c80a83530a7a0cc4593400f828e))) (q (q (ReplayFast.packedGroup 6 0xfd40fd45658d4a13bc2d88564936330540468eb8933333340738c2e82bb040c490415989ba10641a3400582ba00140ac494f8baa1b0c4a7498d8aee161c260494f81fe481a49fc1850325248643781fa922b15d489b425984b2446a413c1b1101620e4413817692271744903473f8b961cfa482cd990a4e30620bdc18102f523f627a847e91b301c404f48cf9706039c5df48c58e3619cc3c647d58faa204245fcc3f0a4e2e0a45ecd410a4e2efa44cc8991aa9219607e8864916f040c0fd48b587ca075a459c0e707ca17b2451d1cb113b20cc40248998a4e2f5a439c8731a5d222e27f88529113085c8e4488180f608ea43cc2d5095a20aa439c36319d921be0c1819290d7109c25e486581f200b23edc0b302890e9e1d08393074e1f6a428c2f10de520fe190832300a6087a245c48b0d0120ae12383cb24c20af4076827f040e029c03c882d042e445c926860105de00b2413c29d066e074a40cc2cb19751f862c384cc8fbb0ae43e182bc8fb7496c8ab83aa8fa7013c4be47c580f221ba3e1c07910411dae33b86e28ea7104423b473f81ce075a383c16f03a51bb6602808d1d591ade20984cc86230f2c18846ad9a2a02345cb466990ba0ff2326c051087518961648ccc8c471bb43074619884e12e2299c4270a650c4613f83110755139634484e48bdb17240eb45eb84961a022eec7bb1dc90a1e02782868b1f05bc2e481d48ad705a4299456581661502293c5a723d5149611a835489d7083413244e78e861d1c30744e58182099a261c6bb0d7e183a258c4f50dc512be2e884d2895b0f2c16a8219048e09fa235c4f50db5117e35e86c10c1d100e1f28402889311247e341578b9e055a041c44d0105010e23680428883190c45b443f88be248221bc46110c9101622688be866718f4965422b820e08aa195c5b724290afe16e8998856b11b426142b180820ac2111c3bd044507662e781d88557173c0774147879a051a0a2c3c1028904d62d581348553118c9794279808209e2149c3bf23410a263168220832717540c9403b8c6a00ea13dc057224109c62dd91de847b11cc38342238b4a492210ec5a525624922109c7430e8e48da0ecc48509da134a0d6c3b105960ff20cbc5a123d502362d2808c83270fd407f81dc82e71c74298415789f2054e26985790bcd05260c183f306a5051e38b87a0828b169c0e1413f8d4a0a0a09ac48509da12fa092cbdd017e3962090c4f90bcd03be2d584ed0bcd0386356834281bb13bc2a0408d817e070a044c3d7058a090c1fe838d06560a72041c0370c2e190404588c70fb61f6493a86eb084a155412f405d82424aba021c61725e600fe3b792648077015446c40318b621214465402f999e0b2467f400789d61cba001c077032d00060008007000600bc49f4001806200040178f0d00063bc40b980071e22119c784847f00d219042a6916b21da3c12017c003027e4a3a001c001006205cc0038003002200bc0928042805f000401880031e1201dc77b853d0b0a162c2a3857d1e1a179c2f08d26800700040188173036a00ec8ee8289005e3c3401f8efb1e121144001403f805e00ec02e80dc805f00ec000803102e6001c0d984b1008612bc06c802f009a013c7848f0504a63bcc77c844b04e100ee0008031024205ca018c083000e038401d8095000e0e9c2c2839d0b1600c400580b700ea01c403982b70a8e0224568808d1ffa3fd47d0803f0a7a2d12046c031001602dc1ce8075074e01c415b8ad10112001c4e88ad7007f00fc0a2846701190226018800b000e1b1c0444031800e00c4070c011008a002a065c071099d000e0378002811b04d47fc40898b1e161403884d6806306cc0dc80d30d4a0352000c00700021b4c2c785850062133202ec1b9036a0ad403c810080b700848b74031800e1b1c00040038c9e4ada000c00108da00040188007088e15342319022800300040188ffd0006408c01b8007036606e481b806300ba3f2c13d804f01b6016c24780ee80bb018c0019023006e001c0d9862500ba01347c880890206045c085904b1ee612c426480d920be094c323911d0a4d02263128063006e448c044405d8006408c3128037000e06cc0dc805b01120aac3ed825324ea214406d405b8206045c021904a8007001c0db81b30372104402884b70a9a036c8c8825304f6040c7e5803500063f84103802d206e016c03c807b01123dcc7d787db0fb24a4c375852724de2204311905f20ce110410e4003806a040c03f806101121f6c3ec9293248e149c2f4889d1ee6049423f4001806201fc003800302a60174000802f006e00d401981ad0c82023426c8117019612dc3f08f870c6609ec11182bf062e40b480592c72199032e0d981b901b609ec0658fc0811b01fc00381b30372051c10980db04f63f047bf8631087614ac0708fd11382222c450405d80fe001c0d981b9011a064c02e810301aa010c069814904a609ec4368157047901760c9808d257601720a4c48f045a051a02ec007036606e481984b10086049406d8f6d04a609ec02e8fc3011220640a44193811a045c0ec87db0112016c031805d032604847b641d9822e001c2c781b30b0a15f42c581b924ea4a4c0ec87dd0a4a123c06d825304f6052495d8fc483b3136403f8007019711fc2a6408d800e0044028804f0196023424780cd03b2) (ReplayFast.packedGroup 6 0x202c617873f1a6515be405856f0e7e3942376c3bd032e1bb244cc84d0e4637845df81970ffe202c6288df507d22664420484d827e32ea11bc237011512b62b787fe86d322741304313901235b203cc1e506260f0c1b482ed07d60c7c256819905da35cc03c8356895b04fc37a884d113222f46988cbb172e34cc61784ad0a4d22f61f283e71949226609f8df3177e350445e85a70782202446f82930f3a376c34184ef090a1e2425f482789ea2fba1b4c13f1dee26641b4889907be34c465d8b97185e1e3c1df8243104e149a426c1e5020604fc18983c3109a233c176831f02ca034c00d81991ae6456c1ab4d6f89de134c35f860f246e18d425c48cf933204fc77b83691132233c6b74cdb8daa19b436784870c1d233e38e813f119d0da66dc8df507c60da245fc243100d2136081813f06263bdc1e1839907aa0fac18f816523d2034c00d929b13320da409f83eb113210040cc8cda86d337cc6fa8c51117a4be4420431383ca0c4a18ec5750a5d0c4e78081030c6e04fc10f80130022040418e804f1df60c4c13d820d1dee1bd472088bf06d235ba3e6c5890af614ba1b4c3f906d208ec3e687470f150da63ac832905f20d543bd8369227e444c21b913a86d30da442692751e1a32ec05e8b969e1b432c86a886121a13c067808d6e9c8339043418f109e0304fc31b821f009e09ec106871d1dee3c343418f011e2337cc5df8d41117a02f4402883304c93c3677b86f51c823c0645f88cf1133393c44c8e5118d63bf63ff83e710161cfa467c3df1a6232ec5cb8c2f1a3e1e3c1e081970486209e41387fe917f233c0738ca3117e30fc1e08805017a090c41982609df7040c1f7810108023bea6b7cd6f1a613bee77b8cbb172e266477cc0bd219d39066f98d41117a202446f82931c82376a77bcccd058e32ea779c65b0f093a5674a81fa9de31fbc08e4eeda3ba00448e44eeb8aaa151c73d4e9583322192119c4f509a1061e0c382328c4b189467e413f827e2d02749c3ed080d227e44f8406827f0dec1e5813f07da0b4c203413f83ca04fa748c3cb0e421aa43d0413f85b630bc09f83cb080e0fac676413f827e040c1f08ccd1a661cfc2e5881311d20f2c3518ba31492101c8cd91bd1a5e0e6c2ba85790e6a09fc14187ab042e1ac48e484d6837f02fc0df4cb78782023209fc13f136232dc1f68cfc896319dc258413f827e2d02747c3c12495392633b878c9c8313bc25e4e0f8cda1e2a428c5130e821c344284cb98d26122c30746ad89de121465c413f996e0fbc70783d5073634c41e58ccd185e34cc39f880d100207bc5cb83c1028a1ab4059813e9c1f100465b42c181fe0b026dbce4d0e6639226dac58b0b0a151a6b7cd6f1a6535ce17683529adf1eb46974cb7936233f41bd8cb69adb237c3ce4cb7936232dc67e486590ca1fda65bccb70796101a6a9d087219e044c89c4d4b8aea15e426b4109a10e41ec084909c99d3163426b40ad815a47741414cdba26a446419891309973174426647e18ba21f8265bc2db168101e632d807904753056038809f002604025a3c1450fde04625a0c9b119f906062ea886503ba134c0c092a095df1eb47414ae78e621eaa56ec0df14b31b0c15e4341a21e0d024d8c3f901d921ce16a8247045f0fd452c415da54a151a076c0ed241e09c438b8824829330fc39f8d4081db03b440c80ed029234cc1ee815d06ba0dfc56e885f100208bc3da89b084b302348f58d7c845f21e4907415d84b205745cb920f1a6603b412c887907ba08bc42f8add10e60f3438b87a30af215d40a3869b09d6267c105839907420bc4915845f0cda1e1432d82b90dae133252cc6c3250126ee36a878c90f30f34524482b9afa361c6b980bf02b1096690783cd149234cc07683dd04b20bb441284eb879a1c5c0a3869b107d09665cb822f10be2b744398ccd14b232ea117c80102922d14275414987660ec45d540ed81da0b0c90783cd0f26040c35180e10f4218943888721133e267422f89bb105503b69078ba301da34cc0a483dd06ba1ed45a04149a41e0f3407040eda41e040c0768d33241e096443c82ed0d460f343c98ae7045e06d40c1814907e60d5c10383ab0cb6092c894802100f248a40ee85750f4d2b9e699920f04b221e417683cd0f26040c577922690f3053c1e683dd10e61ed465b8c1507664ac40de4259a41e1e4c65c8259241e0f3465c82ed06461c84388879302062b9a256d2f90e7d08be1ee8b97199a30bc68a83b3168e1cfa076c22f048e0f343c986a305aa12b413f80ed040a085c0fd83f5249a0bc4189922710f20354013845e9973483c1e68d3307ba21cc3da80e11683305475c83b3168132de3da80e1182a02fc75c4c7f8e3a05a41924c698cae1d5a614c7310d621eaa602c7b51dc52fbe33b847e97ab1c5c1384a59817a0f3425281471492296434188a297471a8c0a347e18fc2151a5c8c6a3233515be40580e7104e15bc0eb4259820609625a3d2f901192c463ee865b057113ae4008b110766023441883cd14b235f439180bd09d52d160a78169038206f42d080bd1b0d2d06958808c962316dc2d98a5889d71e9c192868309d52bbe388872115cf07ec0da818302920fcc1d583570cb6092c02d823a95bb0ff40d683b3175529661d986ed011a065c6be4a498d420d0a4e8c3b3011927060cf81929377)) (q (ReplayFast.packedGroup 6 0x3ed63ba91aa9f670dd420346ef8dde0bda7d7c2e5067f0f8419f4fab8b6649da3f3c3b90b421f9a7d3c1af03622e0a7d0c5b30a593e7e317872c9e3b1c7425442fd835e3c7417e81c49f3b06640e7483f87c620fa39fc3e70e7d385e37d8e169f2b0f24108c3eb04213e461728f709f170f241b34f87836600c27c1c7410a2615127bfc7410e8a1a4a7bdc3e107d239427bcc243076e1f2a7bbc3bb0f390c060d181ce84c720c43e5830104c501e61728078910f203440887cb10760b8c443829c9ee7163c69348bb87a222ea7b8c3b91e9a39027b6d2f911653da6012801f0201187e1c582e30c3e0a727b3c6ff1d9920be1ef882e9ecb0f7c17288069d2b0ee472092691d291bc6378851505ed3d8e1c084069ebf1a8c6b687a099471ec46514f5b8aea48927acd2a70f1520fe2e3883e9eaf1a0c37a879c9c9f0d7c72740e187a203827a9c1830fed3d4643e8a809ae735cc70f43678b660d9a7a6c15506193d1e02280d49e871a843cf4f3d87ae0f74728432b8822104c5a2832a8d4f16dc3534f398b923b6a79ac7150f0d3cc6106830e9e5f1ba43a74f2d8d0646f2353c6a70e261e7a795c5b70d42037212cc5b70d42121412c484f8e2a1e7a17ec30305fa213c130404d809a44cc8aa4f1d876e3c72793c6e9243e1d3a17fc2ff04c1217642e858e9e4b0d7c72841ad87ae06b2790c7ff100605dc42391b684ab09540bb4f1d8ffe20140bb883305f70e2c17d82609e3309541c64f1584fe3c4602782889e1b0bd4780c70b231d1f1e0c587c69df718b4140486b89fe21aa77bc6d50f153bce37a87869dd7062c2e892b884531a941144e9582aa470a749c6290e591f0e32a87c28e331c643c64e41877216840aa81c08b1f0f842c7475f80ae1d7a19fc16f0b920cfc88781d49b6f0b5c7494d739c421ec4703430da4d20c326b7c7190c1d0c4e2d383c1062605126b6c28304fe354e02788f899b7009400b80d4982f013c026831e980b30146db8e50980b301477287371db5301639a873d1dad2fbe1d882668bbb1c5c72441c7838e17725a2c0270032034a5a0c5cb07d20752577c3cd0e4616cc3d34a2781be1342420c3e9108127b61bd84069397494c0d649b18ffe149a4cccf1f0f363c5a482c3d707f900d601a8b40905718b43148324806b00d416b882a82bb17440ae482b96820dec41548bd81be0aea44ec42724f922663368ef290fb289c3d88a86849b0934058483f8e7a1eaa415cb41006a208e1e18e9290430af415b8659104115c61e69196821315c441141058212354c082810d21f5208e7738c051d0915c62b887b115dd00d601a837b1681205e374925f0e491bb628a85908c3f08941a945dd81da208c18f40ed863e18dc1914035806a03b401a8cfc8ae3177474344d3890a13bc26986bb1add08560df873e806b07bc01a41bf90260e3209fc3210c6620fa044c67709fe1b6a03cc2670a5220d42b8885b094100d65cb8089027e01e41e68035094a1e843d186830b6e06fc10a4089811204fe03c83cd006a12943d08a490d06187c09f81bf877a02f416382430dda052644e8266827f187c01a8079079a1e8c2c985790aea1e8434d86831492129409f8d9907ce06fc40681e5029106fe09f8d7d138e272c400887d037e20ac0a7832309ea0bc426184cc8c3f01e41e68a49094a04fc6a080bd0dda1ffc402880b106607946fa803500f20f343d187a10d0604fc6a089ed13d215e42ba869b18a2172c1f481d701be187c190820d1dee099230fc39905e2101c26186d709a501e603c88170c3d221e1128354902f01e460c8079177e0f9c1e18c170f1e04fc5d583bf04860b1c01a81e5170606c439f880d10621f2c27282e317f60c8410684ef04c2098c059868304f612f203cc9b100f115be341822989de221a113c229044e454a12cc541097201448f44079835e00d409f80791d0a371c6b2878f077e149c05e82c704861ffc402883304c20834192816502c20964190838f144e28ac0818e9484b30b8c176817707be38c203cc3c3199a01e40f28035027e22f412c83bd058e090c40b82e305da15ba40bc0bd077a04fc1908323041a0da45a24259827e365c6ca87ad1b3101e666683c3006a04fc0f28ef700f222f410582e307320e8417882ed080e09641de82430adf205c7738905194a15bc3ff4817877a06bc3c881770ffe149c6984259917a365c4e592871b3205241e0880d10021e3412c867319b501e6190832302ca25f43c6403580f200d430fc0ed17c9085609f80ed1ac902260768dc6806b022438b8079042a187c12182c7017a0ef439183cd035e0be40768e871ce61e441f381970ffe201401a81771066039c171826704c231dc341820d063e17541e6819924ee1c8c73987171d0615dc775461f827e35946cc82eb8f6a365210acdc71bea1ed46f8408980f22262030d1dd002247a201ac3e70f22090c16387ff100a20043eb883902ee1fc4419885f05420a74101811904ce098435a86b300c2187c01a8215102e491c97082eb011228a49224899827e03b47428dc71aca0efc29382c7048602f4402883304ce1a0c74386f51aca371c1638243113239a45138a2b02061eb4741871b0e1a130c27788db85c21b82467c5b1097122661df829311b61392426c5d5240d01e60f28079109a226439183c3172e292445e86ed0ffe) (q (ReplayFast.packedGroup 6 0x160c23a82cf0d9a04f47f884d6827b0ea41cb813c82e7146c3ae853b1d8904ee783861d0c5a01cc3cb87950af61e4c10286d90d9a3bfc78d86491dde3c4409d8f230ca6183c0b9917d065e1dec916872482e71e4c78f8999149a19dc3b68a9082773c1c039857b0f2616243d4813b230e0c6429a8ef51e3e26642908ed482773bfc1cb839f1e06101c3b183fb1cca19dc7454073888e01cc09d8739226904ee03984470276458489a41698b1a15ec25d80a3097104ee0b9813b00a605a41444173827618b422381730cf219440ee80a30fa609cc14690f10dc10a36039913483bb16342bd81dd04f612ec36984c082e701cc0b9875f226905ce2bd858902e507761d4858d072e15ec35284bf0db20a0a09dc13b00e63c4c22c9038827701cc23684571e1501ce024807305121d7c09d9131207104f6099813d050504ee039875f00920a242259131204901ce09d80710b06163403984ce80eb44fc39c4073827601c42c180210f2e16343ca8205051a01cc81c862d056e183a039c13b00e63ea403a8fdb00e23dbc048858d0b060e7c1d282bf03ba0d74198835315a630940738cc10d86135a146c45705190afe223857b0b1244c48999161054a226a146c13b00e20a34368858319d10a3609d80710b0601cc03a858d057e0a3415bc65109ad0a361cf83a9056e3dd47ff8fe3051a06a47d88fe3073e0e942719012857f04ec01087970f2a0814896860f0c5a112c812413b8092111c04f813b088e012404f83a9072e0afc8a1845d089640d28a1d01d08a2408210dc3a9072e086c110863305050afe13d82bf0e7144fe2c6857b0246446c25f446583323e3202fc05f08c944f629d843c883f1a1420f474d8f2a1e4c3a651398ede40ba3add0450eb641223a6c3191ecd12d63ca874d0e9e14e419484b5223144de24c842288cb119494b5135a26a3c1c22c901ca26b112c2318f0aa267115c807513188ae118480e512f9fbe01bc81a512d8f2e1e5410284110c72183a321c6410c863f6a894c6170c2a40ba891c3cd0b5a465a890c4852539447601b861d0849354e18c8d52a23709cc13d51198c9e459a324c499007a192493f5117a41a112c90550a3a412118c8515093a142112c8515091a122112c84951158afe179a094d0530251443e2d8852c913f0f1444f50ed8b564b442f350eb87921e82872c3811c91435674792f903a9434617683710951433e350884e982f0f245244aad955a305c3508c170b36433c55483c906862ab2867c59b219e1efc55a50cf8b3616545578c171f16432e554909f8f6e2ae2843c67108ed1a5634a848697db175c8e7445b87720702227c44f08ca116c8fa408380c6020a42cc3b317d91aa61e886a88e0f0f84383424d81f609321f1c3e310b108761de821c97ef2fe42a88bf6a0fb0f8c6d9507b8e92151283cccf50aae33ea83ac3dd07b20f5c6de4c7f877a070a5f6c3bd17d929a61bf8c7e82c3155c2ad8a688127058404950718b36165c5c9506d8b8617142e08c9ea0d318d421d50678b86171456648b581ce22d2831c1050216041c0879080a0bf17442a3505b822e045483c4fd98afe3f62829c01b0022034a827cde50aa237b2326cc9d0aa2325225bc4b70c9932e62cb85951a25113e8fc844f23f9092e307824b1971113684f9099089a426a825c2c71ad5411e16482cb1a8d3d4e1f98f52802b008c00a80d6a05b08148164889879609fc4448282a08716ec3d3503f8b0616342664c178b32166c55b4bed878235a2452c4df09c22fb210bc0d5042e229460b4aad8b36165c5564aef8d462bba81dc59b114d246648c84db122d40de69b85611a2140ce1d981c2a05b082413f502b9cc21ecc7324dd98b2e16546ec50278c661aba049c51501253f967f28ba105922e7a7f2c2cb058e2ed256ccad91fca2b5a151c73908660a8c31a8324a04718ac99a501f95f62c2c1628b3ea037166c2cb859517ed323e80d85590aba323a80dcc930aa2326a80ad07d212e0454852500ba01615642ae8ec8a0173b7c2a88ed29fdb15d47f650098b6e12e23b2c5f70ec908fe11f8544918f1dc44634b79817e2de2177c0cd00590636319818c81270bbc04941318be604c2803c5990b36165c5ff40138026004408050058b32166c2ca8c08a00339ac6b3822317cd3ff696d84cc9ff318c4219464d8c6219327facc2718620d8c6124b7f818202f45bf4ff18092236256cc4e109b62b627eecfdd1cfa15747384fef830a151a7f0c58f164132b61638dc4959f2b3c6564b43a47e2d742b08b42995b330c7f08cb0959f32b45674fed8af2133255dcabb184e0b246114fe99fd239d42ad8e609fd315842ae8e5a9fcb137c6824fe1858e2b527eec5590aa239d27ecc58709ad2b463748322959f2b3c5684cad85960b246564acf858a2b3a7e9ce411fa34be42c74fcf803a00440b54d6f8e1635ba7e6c60b0bf21caa427c5b3109d0a7e2e5880b11c220e40ea87ab053e05b48b94fcb87ba0f6c6524f21835e05547908e408d8b08d436282ba9f8f1bfc7b84fc185ca3de27b3c6370e4d385e70b8f671c3d385e37e8e168697493c1a5405b9ed2016c30740039f82000a7e2cced19be0d7c67e4e4f9c9e387a7e1c8f9044218cc3d04fc1804600740804623a4a2188c2c8405b80b6009c0804fbb899211da7dcc2f707551aa635487130f41) (ReplayFast.packedGroup 6 0x162429a9057064e14844cb82b0807f020c0378041029e00340b480730af6162409e86370a6a07fc320821f007e415a10fc6cb24c628f20ffd04d20ca124c2908d12827b020c341806f0082003403981ff027a0a1c37241ff810618740378041001a05a40398795040a41342498d051326108c23d8867009222e410f8253255a130c830413d8c3a190433288ab24ea1b2c12f8f44810701bc0068073040a020c828863301da413432085d881db1e5c3ca8793027a19dc337860f134e26b43d689a2810701bc0a7800d00e61e5c3ca82050f9a03b431b828d0a3a341c4cb808281db01bc0a787cd001a01cc076865f08ee07fa076c06f029e1f34006816900e603b414785211a0e265c23b82310f2e1e5410280a30c660ac47a540ed892a344c290906f207e1b1c832406f8af61624037917d0a5a03b2158c66f0c1d0a3e83780a31ea905e63cd8d1881db01bc8be8053001a05a4039879301da415c1588f0f00c600dc1478f4502f2413423d8d071a1e341437d849908724144458800f06b6449c7fd4179a2fa415c02980730f2e1e543c982050c5a461c0bc905109320adc1934179801e05e215bcd191326344c30786fb0ce2345a147d17d001a415c310816900e61e5c1d48795073e1e4c10280a320a20adc7fd83150c5a1e6c4d3860f0caa19447ef82b920aa0a3c66843278f26225218ac40b0f26413423d86411a0e262c6878d050cca1bdc3429240856f00340b480730f260a1c139862d08f6343c682868919650ac6076806f034e00348be905700e6404428d87731a0e3484157c67708ed097e01e913682f30e5c2c1839f0af61e4c20385e7051103b6037917d001a03b4249849502f208c4363903e846318b403987970f2a08148378f4f050e400c15b860f0caa19447f3888520d505e624a849322fa01cc0bc81db1a0e106c20e81a304623cdc7aa8f4b1dde1dc40318449087108c68be80a3202e417483788c71e2d076e006847682f345f400680730f2604ec18b863302f241ba076c00d02d21e4c68c8d1b132601cc68287970f2a081423b862d0c1e19c43d68d1680df00340b480731f1e03b468287cd00de344c23c851b054a3e62076c493092a3e5c0518f2880df3e140068073072e1e4c1d282050f9a01bc31b862d01da3e640bcc477059d01be3cb87950b06162403785451f3614ec3b4899b1a1234a4041d0870c1d01be041853d00de3df432783511f01020e3e687970f2a160c2c480830a8e0d447c0817922323e4c43b88b1046105e63cb87950ca6183c25a89970ef6146c7cc408393363424307865308ed01be3ca85390a7a3df41a88f8100de45ac9738877065222c43ab82310ca63e4a033c6770ea5003603982b10c8200348be828d0eb2019c262877d11521bac33f8f7d01063e6c1a8916d1f01020e320913c80cf003431b87950f2645f43e6872d06320ac432080730f2e160c2c482051f12403403385471f4a01b429e867f0ece266c43a8fd70c1e0c9c32d81db066a40c2033c00d0c6e45f4102807300ce3e240ce847d1e0e018c3f487d90dd612ec1a79030801b0ac4320806700e61e542bd87930b1208142969129001a44e48178667115222bc37582ad0cfe3e94041851f1f12066c23e8f07059e0d3c12f82f9062e40c429c900d09760dac2f99298810740bc2c4857b0a5a01cc1cb83a51a0e11f40cd8f8903421d8c806400d8b1215ec29682b10c82019c0398083001a0abc683847d034e05e4450876f11521df4375867f03423df20bcc64102f23e62157c51b0a3a3c7c0d38f98801b0ac4041864100e6003428d851d20323c7c7cc8779033613147db82af1151003615891290b1215ec296864100ce01cc1cb8793074a341c4ca8d2308fa0124006819b0646088466e8633062a40644698f98862b190420588a10ede1be445588a90efa491493a841f1f2d003632085830b12151c68e853d1f461de400684048563019c03985830af6162481283150a5a419428d8d0708fa0ac43e9819b0a8e3ec429e8d1c8fa7404c8328397074a3e4c3b1c323060a337218ac067204a01cc8be828d0f9a3e4c28e8d07062a11f2146c637051917a631b917d06321f3439644e38a361e6c74c43158eb240947c9851d033a3ec429e91110bd20c52260c53b24d604b2158c51b0c4201cc2c187930b12069c7c982b110d21fd494481a10a8e3ec429e915f1f921bf47634289a4260a2225dc6eb0f2e1e544c7860f0cb645b47eb43458f2a196c1a242cf9a1e341c3818cd8807f185c01f827885130a2468142bf880e0fec67a428999fa05ce3d78d008277014c74b4067851205cc09d86770b061624398854500e614ec1a7887110ea49d494482bf00ce1d741548e39201a461c7c44067827605cc2c182890b121cc42a286770c5a0a3429d82bf069e21c493a8073205e406403391870a3a3e6215fc7691a51019e88e86d300cd05ce144867700e605cc3ca85830b1240c432988d1096a3f5a0b9c5890af618b4146852d00e61e5c3ca8583040a05cc32988d10c1e0adc25a8fea856f146c4cb4173851216242bd862d051a14b410290770a3619bc3cb87950c1e1db453740678b1215ec29685830a8a41bc814817300cd0a363ca879322fa1f3439242898c5a01cc3cb87950f26081409ecd11131e343c30787ad0cda343209dc6d3027a04ec78b413d8b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4162002c03d007e01248088047001a1d7c17c8073000a3fec33588af055a0dba002c03d007e003c8be8f8f008e00343af82f904f6094c039911b02463d1482880390c260ccc45588b109aa1fcc1ad92ad000a056c05f80090282021c7d6819d1e1d003e01f803d00924044006912d0c7601cc82b90cd007a00fc039800d225a1d7c17c804720ae18540079055072e01241d283230cbe18ec45588c90e0a1b9c82c865b206a3f7c88880991f5a3fec0cd847f00e90126023803d007e00343af82f9225a18e413d80730af6162418c813b20ae14c47c782390a3e44fc020904d0c2a214c007c6590cae40d4897800f20b1011e01e803f001a44b43af804920220c6482b876f0eba011a024c7690ef2011e82c8653209900fe006875f0c7200fc18c804900ae1ce489581dd008d015e006803f00921d7c18c846f008d0126024800d0ebe00fc31c805700ba12aa02fc7450a8901763c9871d1a5e34dc029c7af1a69012600684ed0a0a1ce2023c7770eea404a021cea70f5e3a9201fc00d007e18e409d857b0b1214c402b84aa807f003401f80570c7212aa01fc00d0ebe0e5c1d284a8807b136481f800d0c7210443ca82050985003e37392e5231a1c12006c00f00fe010c26c8169001a01cc80e803d08f600fc81e80a31e7e1254682403f801a407401e804309b2003c03f847b02d201cc2498d04807b003c006901d006e010c26c816900e60814316803d207a1874249842310ce22e40238253255a00fc8204047801a4074021803d207a124c007803700e618742118863248e18b420487970f2a0814274897d0032183c329865500be41247ed904526060c64807400f808613640b4800d00e60814007862d203a00f481e8493207e00fe3cb87950ca2183c3c9803e807b003480e862d008613640b480730f2e1e543c9820501461b1c79f9041092a00fc30786530cde0a6c824400f808613640068f0b0092003c01e8139008d00f602184d90b1a160c065400f8086003480e9039001e40f4249804909b205a403983a50b1208147fb803d1e7e014c7ed843f13263dbc038806880a7010c26c903f00861364029403d8c2e1924115806b20820a647b7400f801a407402184d902d201cc051800f00ba3cfc7fb8253007a12547ae886724ea1f9445580c51ede01ac14c91cd208101ae321817080d3047c05391c9005a057c0ce814c8087010c00680412071017e31d86510ca6195482090491fb619ec37382012489010e006901d008601a402f800d00e615ec2c4806b2082403c3bc866b115649d44308f8d22fa4114296851b1a0e0e5c1cf87930da21414203828880df348c3d78d2480d7020c0358613001a01cc785904500de49d4455876f0cc218fc32188c12091017e021865f00d201ac006807300fe017c04190450af61e4c2c4847d0a5a138a02fc00d208201fc32f8073072e0e7c807847d0da20afc7fb404380d2010c02f40838f2a1e4c2f4405f80be18f40358613001a01cc80e8ff71e16020c0769275115611043308fdb0eb20d143a6875a81db01cc12f8f3f04e6354c9019045062e09e47c64083806e18f43098073072e0e9497588ab24ea097c1168f3f091e04dc13980d9038e480a02fc06b0c260034039901d1fee017c8078779066622ac93a88c904be218479f8f8d04e645f4901904505f2146c30d405f80d6003403982a500de411493a876f11560cca021c0690c7a01ac309800d00e640743248f3f239a22ac45788b124ea0ab41ad80831e16447428b805f1aa6010c822405f809e01cc807805f1f5203b4822827908c903b63ca87930c6e1c9447c875925fd020e006901d00e6020c430917d1f19020e80e904504f2068c7c6406f801a407403982a5208a09e40d38f8c80d7003480e903d01463cfc36990390dae3fdc364904100d63c2c0c682530c6601241108073072e0e7c3c991cd115a210c7ea8f6f02563fc428289ed051101ae369903900e601ac8e686c9208101ae0518f3f00e614da034c00d206901763cb8793204d014e2c68583010500fe5208a6514c219dc3d68a5c801f1e5c3c9863304ea1aba006c00d02d201cc01f806b1f1245f402090250c8244a40078f3b0cca22a4375805300ba3daa029c0692569003e01f806b1f1245f48178053001a40840b4879300de3fcc0079029092e05e2037c0b3008200fc0358f8922fa014c006902100e60b0c08a821b062e01bc129825d237240a2037d00d205e409432090cd11aa22b2035c00d007e40840b480730f2e1e4c102806f2052028c31986af1e76094c13a8ff3022a04f4076902508f640fc08a87950f2607e40ed89a700d62b8a0fcc1150f2a26b4572806b80d63f5c94681271ed5076e3d887ad0fa20b4209ec7931a1e344456b87af0f6207e2037c14f001a00fc810816900e61e5c3ca8793040a1a0c02090250c82184c33288a9027a263c6878d050d12125c6598f3b04e61b7c0ed84bb22ca40c40378fd683b701cc2bd87930b1218dc10c8535059e40ba09ec04103b5020e14c84ce80df1bac923840b0402495488c873b0e7a491469c86851a35010603982050c5a03b201fc00d02d201cc3cb8795040a020c01f862d0082124c68289930561010601f862d010601bc0a7800d00e6081402087cd0f2a1e4c392872d0eb21dec3c082f920b2404428e84c08083053c3cb87950af6) (ReplayFast.packedGroup 6 0xa9a035c0090c1d00b6004802c80cf0b6415d4057809610d2024d15b06ae4a6a023c7950af61e4c2c487270e5218d4297403f80c61164449403d9ef2217a015ccd519ae0d8c670402787420e4c18f40218012031c177400d801a39bc3df8ec0801b1ecc3db8e6a801301244cf80210f6e00340048049133e01d4528802b00cd0086004803f007a00240138021007f003450b40218042002403a825b034e0632013c0091476009c0048a210092267c0fd81f90aa22892013c049133e0024023806b00e900661f682d324c1002600482db078a009c02b81ef0d46305c00c81cf03e60dec10b803e8033015c60b80090d4607bc16d83c50bf200640f98ba30442092202bc04900ad00fe3aa840680130024024899f0196268a004c049133e07bc00483c9070207940f9803f038e36dc006812b09ea07fa004c049133e07940f9803f00120b5c006812b024624cc52684ff04b9002601f84ef0012181c2fc86af0dba003409186771499085633b878a826f06c43c883e9042900fe0f98009082200fc0f78b450a7d00fe01f800d131d032e3d989ac807f032c1e4841108f2002430386010bf2104c30584cd09a2175401f805b07da0b5c22a40cb8012181c30085f90826182c35784cd09a2175401f805b05ae1b8201fc00909a2104401f407387520942004c009004301244cf4009804226b400487b7045601d2010c6c303de26b43d980cb001200844968067001a245a010c0730196009c00c80d5135a1ebc09b8009004207940808789043e05844fa8a6112ba25d405f80e721a5087e0048021004e032c0f281010f1226b43d785c300e6104412e91bd0d8e11dc10f425d93ea29844eb840312e904de4d6800900e61ecc065813700ce297426f892c826f246426f84e11481032e06589ad0f6e00240f9822a819707cc03a402b89ea2942004c00909ea0034015407580ea28ec3d98a2e80eb1edc3df8a968057285c3db8a5080131b4436486cd00e6008400c8411004e01d40f783c90d8613d427d80d50056101c1cd8283013e23fc4c1898f12fe0b1c004402ba37a16cc2be90eb06f60f243c98fcd1f2a0ffc015407589ea04da039c4ef019601cc03a8067019604de00681371499096e0238a9d0f7a28ea023c7b7008d0946002827e84631f540eb400f85a6003a10dc3c30435069e1e98a49034d08b637a81dc839f0f440ee86a31f563f320e3c1c7039d08ae208800d055e285a10fc00d03fd00ae30385f900560064305802704420bdc1d582510d460a0210dc37d080d07fe48b89bd148225ac20189e483fb1a848cd41f9882a04f20eec3d10d461e820edc3d11d39073e070832a838f140c065c5b70195069e00c80270b760f4c8cd86a301ae0c020c6c67703f905e60ea8171a5f239020b4c5b302c31a8c8de415f87a6073a0adc5b70ae1053638b83cd0645050617283610e6e0cfa09ec5d31fdd04ee33b86e482731cc42a54123809200340918a4b026f1ebc52841238822048a096c71d0ad504ae2e185c512f1048e33b80ed89ea11da01ec4110a0e00f2065c4130822471a062c2d324e1012627c84130b9e133c0248021004e07d40f38420813317342a340478f5e28d2007c3ed0f91003600c8021001e111c04f8047082207d40f9819d034628ac2ab855b144a00345104047801e111c0108019008e0264225845d001e111c0108019013e032c90683fb027247ea04cc411001e111c0108019013e032c04c83fb018a114409c91f4819706a400740c587f604e48fb40998822445c2289208810f16b402ec5cd0bcd011e27d809e801f003c0238057934e021c4cf400f8822015c22c800f00d21b4c023805d21461ddc04c806b132e156c4cf405d80ae104400780690da6011c20a80c500d61dfc3c0805d0a8a15d43cf40c5888e18042fc867880d3116423684632431015e22386010bf2015c33c8068813329fc2ad8a6f0b6646f451787b7152d015e04c806b0822003c02385f90032105402e80690da61b6402b814704421e043bd9091212615142ba9277237a0f44065844b215a031484c40cba172426c062c25b0d1901a620880690147112c22b90aa80af011c04c806b00ba003c20884150da6051c3cf90eb0aea151402b877f21263f142ad899680d71c540354099808e026454580470132028c53f8a850822003c062844b08ae42ac36986cd215a42bc3cd87a921621dec85940c58822429c23090b70da61b3485c90bb0f361ea485e877b217d028e0238099150a1eb45454099934e021e3d789ac81070f146db407595221ebc54b40738f721ecc54e406b882210547d0405d82c229dc2a98a6c808f104489a800f00ba112c22c8f05008d01a68538461216d01760078411226a0174784804680bb003c2089135108a011e2098415008d015e20a907a8093173c35b40478bca178c2c8400f801e104402090a708a242a2020c45d089642d2007c463001d00fe0938478807b027423c4039817e1842007c41108d2116490b400d8a1a0c748644009889e1132002c7950f2e01cc006841104f618e4896803d007e011c0249011000a145c8b08239227e3fec020904d0012459444540099fbe40d489788970ff6416432b9054800b00fc01e8049202200348968073000a413432986550011001601f803d00924044006912d00e6001482a86590cae002681a912f025a)) (q (ReplayFast.packedGroup 6 0x16c08080171312035c00540178202005c0af88fa8203040418b898883b30dfc275405b80b60b7c4c4815f83ea26a43db899c8243030c451822280b7016c36182d702be04840ab815f00b60b5c0ec8121054228dc16a89b7121e1b0c103896501be210440688010a4e07c44a542a182be0c5a104c5af05a1081e103820907ea0b020ecc05b02be0b5c0ec405b82be0c5c02d82db131104860908f5080b7057c4d2833103ee057c02d81d9862e28c202dc32902be0b0c090887d07c60c5c4db8a3703ce0f9c12186090c0617ec306805b12ca039c39f880d102220c441d82f70542076450c43e393c61ec44fb43018b520c02194c15f125e0f8c194890e87c7057c49789350f5e07dc491415f802e23ea090c12102be28da1e3c7b716e90ea6371867d0dc90e9e17991be874b1d0c17a8356872f16cc38a884f0d361a3c3d18783072219b48c7806a8713143c89043858ce61c621b7c3d3208507160a781c4855b1d2477541cd8e3a3924156404d839a013206dc5b101b501762d4805c86d716a413942cf8b660b3a0ffc39b03fd01ce1cb8072800b00147df42fd877a3c8214fc3e7053d089e1de82fc84030804113434f8712187a193c5c707c5002610b800885f70e1417d42f7877e1392166c37f1e3907fe1d481fe850b143482f420b8f263e1a102c2050b3616541058cb903fa2e52105c20504161c5413890cf20e1082e102859b04160a140fe8b98850b08142cd87bf03fa305c5c7420b8b36165c5c98d1703de1efc67b42058b3208149088d00840b16642cd81ef17350726163833e81af0f44351902c81a70d7c10e4025817e0cfa00bc01707a2040c10482050d460a148cd82f6802f040c00b80250416035c06981c91491082e79581030f260dac105834f07920c9c200925b0afa46f436b82d71ed20b32199c5c5080509de1dc808c84170dac0d4807f05860bbc0d1820b003e24ec4ce8991130a166c1dc84df0665082e105820504ed0dae005834f85de26744c487b713510c9e0da8793064d0d16059833f850e039c3ea4335a376179a199c3331de2070a199c0bd017e26fa18fcf6d0a4d0aee1eb89cb0a4d097e16283fc84ab16dc7a1416b858a08720afc7af146104863de87b7153100a62e680ee803f16ec0af400b8016007c014838f041608141be83210e2e04064d489a503ee0aea014c9a9003e0dec306800b07d6180c3a78029003e0e3c1058205063e040410389a10e6a47cc12f81992311040600583ed130225ec16383348053002c1f58986803f26a409082bb00160fbc4b089a900160fb400f802507de07cc08081b107d60f54014816b03ee07bc19f834f04aa1cfc49487b3124509561728791101a3de4199416b836207cc014800b07da007c01283ef02020fac00b81ef01a60cfc0b589b5121a09544a3433f802e009406989b31212251412ac2c701ce3be20b5c1f30f2206c400583d505ca05ac406873f125e24047c58345123505ae00583eb07aa0dac7bc8f8b067d00a600583ed004a1e441f583d5002e00a410289af13e2277c4f08907076e0b941b78f8b03de279c0b5894101a6065c05e815504a90dbe1f689ef0f6607dc4f4436b9426274c7e08a06869f28443d98a0c869b201c40e42558ffe435c12a90d8868b0b940d883b70f22090c7bc8177101a1ffc39f8e4103e623ca19fc00b07da0fbc4ec89b312c626bc4e1893d1c821ffc405873f03e62402199c9cd0f66271a06dc4ff0c31002e0fb80db00160cfc53d87ad150d002e00580db03ee1e4c54c8a8d0f662a0206dc38101b50cc64d482bb8f5e267206dc00b072e101a005c0170412007c105802506620f2415d83ab0002002c341834301b50cc6198897b03ee0f1c1038209127626944ce81f30b4e23ec8f587ff101607944b085c5116a0cca198c20904160eac0f98330867f1ee43d78a92866b07cc47d433391e22602198c017003e00940d980d300150c9e1f783c924b5048609081f10052005c0b582b78b520b42090c1f705de269419381f505de17ec00b860d004a0adc48781f11296173c077812101aa28642d480bf0e5a2874381815521c50cae39e833e86531ec449a432785de281c0fb89fb0f62282218ec5050ed50c361868e8e86330b9474a4317856e269218ac4fd0bcd0c0628285e685ef005c01280d301c2336a177c5ad05a313e43fe42cf8e2a490a15fc7cb08a50aee0d9879307a6496a15bc7b113510ac61af8fae855f0d7c7c840a18e460282082c10520c6416c845811121a5028e06080bf176101a61f08e54808301a402080a3214d006e01a8b6a8023006c00880d4800f174400342ad825a1ce453442a78f1e167c42a42a5a5f2074a14dc4f10a810a3e20b8522851b18a493c426384c63dda143c5c5116909e605e8149070d09d62d6827389e61ff212fc3350662476a04ac09b012a00b212ec3d111761aa493b869700d501d632b92770cfa01d212dc24724c20e3c13f411982321fbc0e142518cee1e0a0ecc6b103b1092e02884b7087618d43d340098012092a124c0091add05ee004817a845700247bf421f8012134a0c0c0090301085e00484c28427002443241ff80120e9a0fcc0090425073e0048692838f002422f41a78012139a0c7c009031d059e0048166831b0024918412b801248aa091c009246d032e0049228818f00241a640758012) (ReplayFast.packedGroup 6 0x29cc2a88a788827276c061822308262012201c84f00161a6c34782a58e8a1d040354039887e00e41528a7d080628a45448791041606bc204840f081a1ec4541843514ae169442b87ff10f622342208a05028e2e8c34189c90186128a220c20b0b4a00e422089c903b607742d986f5066229aa220c20b0b4a00e4204840d018620742518a6b0d06213a21ac0391512100c51487b1150610fc1528a7d0f22082c0d7840f081a433c2db86a114d615c43cf85a1140a1bd442b8434887f00e41528a7d0416100c51483b315120f742df85cb0b8e25bc53a81e3127e24944f582c9006a28143d88a830302295c4e8880110be0ff43e3835f141d06063c981b5090a1a9c2778f2b0b6e1a84524859109720e3c289851500a2073c0c042a580722a24152840383e600e410589250806169c54185a5182e295a201c03908061034207803915121e4410581af087e215c3ff8035140a0ee40e180b304ee295c8f589c90ae6205439f82a113d510fe01c8a890b96100a21ac88d0661108e08086e0883f0e4c245441185ca0d847e3440383ca25ba198c20b0812103c0aa8522849716c4208420b8072082c54480390416255c22a820b0072092c22942a58f6a28a2125c03904162a2401c820b054a2a0c1258039041607bc4ab42a5841600e44ab81fd054a10d4105803914ae0cc44b78a6b12ae100c54481b1081e10343c8841e8807466c34182710dea1024207840d10f6223425185230166053c00f43318072082c0ef8956854b00e4105895703de28a4152842315050a9601c820b23c6255a105c5df04160a944ac87b312bd0a962ed820b081e1034220895b054a254c2ad855112a2255421f87c7129a25240f2893912be06c41f0879110aa100c406816d09ea210406f815c854b082c7c583311299082e1058497054a07bc3db8a1f0ab62852152c20b092e0a940f787b7089d0a961058497089a125415244978416113454d8a730ab615745278a95092b07f433b84f500aa11da23dc199003d113e516855d143d10e68549145021647da105c44d041610e48f18a9a8873082c22691e3054b07bc152420b889a11ec10587b3151d082e227847b092a170c3c88409081e10341058a5b0b2e1edc2f0919b145a1a0c0f0849b12e210e443d44958f6611ea227c47b089e07bc3db8a2c889f07bc2ac844e88f707bc54a87bf147111363d7844c88cb288c2a88a1e88533e0c23b8429039d117e09187451c1d11560f78a2888a71ed453e444f8f7e288a226c1ef0f7a28e2224c5c526320a1a220c03912ae1ebc4af443f80720cc44ab44398362215a211c039084508561c08214886b00e421a8a6b0b3a295a21ac5950b2e294a211c7b115110dbe49887af126d0cc63db895e84971ec4514405587a616ec125801f00aa00ec21d863106dd0a963db8a32807300e40fb8a39007207dc1558a1b0f2200e41528a15066207d40f3891112ce13742e585a5080b1024207840d035e02fc202442183ca25da208c485119614340dc81b7082206248644411825600b4218852e88171b84104c709031900e610482ab00720a9451f8a5505a216a42a98a52841300e42e682090f6203bc1778a5e8413173401c80ef14c500e627c80390b521ff201cc1e7082200e44b6820903e2254a104c5cb03621e44207840d0b4a215c3ff8223138a43cc3d88a7080731044104859d081e1e4420680390362172c42b8855101a1ffc21081f50815108642080df0b96274445a8943082b1b0c0ab440b8f22102c3d8893080730a9449c896900721052208c2a5149e08244af8039082105ae1ec816a8073137401c441f8b96215a20ac1f511ed10460fa8936854b1044152827503ce25ca208c4110f62105220ec8010fb5106e34186da882b0a940f38976882721fc2514411854a07dc208415f891a11dc23f804b02bd10460f389668073102420689d10b4a00e2152c2750549102e207840d081616940fa88570ffe43cc1118902881707c40fa88f4880b1fac24e44038362103c2068573102a07521f7c5cb0f550a961f782a503e207d420187b10f1e06c4207840d126e257c2d388570ffe32dc1558a62854b07c40fa840307b616fc2e585c9126e257c53c84f304e60aac2bb878914c6151c06f8cb702da0a92201c40303ea07dc1988911080a28e218ac5ab062910162cf878f0362103c20685cb10ae1ffc65b82ab1435100e1b581f7143d0fbe0fa81f103ee24c44ad8a33153606c4207840d0f22172c1f78573101227441558a5e87ff122409543ef8b2609ca198c1f103ee2532084c10906621ef43df87b71dd10cc608483311d121ecc746401b8f76006a1f1c03516710e5e01a8b6c86631ebc3dc8e8a857f0f743c8824307620afa194c24705aa35b218bc4ed11c50bde6a387b71a790b0670b8e1d1d961c0c77142a18d4a031212ec5a5114d092635186e08457173c27688cc8017002c1cb40958016025203ac00b00e9087e005825c8043002c01040098016002210bc00b0c45084e005824882f7002c0bd4207801608aa0fcc00b043d06060058180839f002c10b41c78016084a0d3c00b03f1063e00581ce831b002c0e341678016069a0afc00b031d04ae00581668247002c0c64101801604aa06bc00b0245032e00580ca818f002c063406b801601aa016c00b0059016e33b9334802f036c2c3889c8017))) (q (q (ReplayFast.packedGroup 6 0x344016442181be3d4a190c59b0b2e2fe20e9c1d31a550af621082bc83a70c840fb832103a613e4206c6c3068b3fb416841d380ca074c67d82c919950cfe74082c91bdd0c8669387af1a590af669f82c91ac5074e0e981f7081a074e0e9833f1b22019476c8345093230441c387ff10163b8422483ed05ae079464e884101be1b0c15e839309820c82224cd9118220e1c3ff880b1bda0a1c224449983de0d12224c1e519390cfe19f81f7067e10360e980651cfe3b842248ded03e230440f38c9d081a27443ff880b0d86210406f815688933b840f38c9d0e7e203440081f118222744206c2ab1d690cfe0e98ed9068a0f1419f84c106423b821b7c3b903850cfe1a282db078a074c76c80651bda079464e8ee106420e040f7840718220e6c0128eb50d4a0db41418e9f0166138419f402589be00921a2c1d3081a3b620e9c34503ee0d140e9806506de1ec4696436f9d020aac73381e718ea0fa42e581f117c632dc3ff880b0b9e13e436181d701be054a0e9c34506de112425181d300c90ed6352891483a7079c21f83b509f20aac24c80bf13a21ffc40087b11016217c6f78c9f07fa039c1ae844d168e074c26e807f02da3a840d586771c9200ec240444986de0d140f8849a86df0d14032836f17c63a042248dc4896b02cc48a44498556399c0f38cb71dfa31d21b7c1f1068b0dbc2248344887f0f7421f436f8f7a0d160328345096a0dbc2718d8d03de303429387ff1016131416b83ed09820e4c0f28c9915ba210476d44e386de0f1426084c486df138c0f7836f00ca139427084d905ae1ebc75086c30ed513961b782d707da019426083930f5e304c6c980bd15ba1132271c3c506de13061c08db689570b4c1bd8822895312a42554345898212d41a2836f098b3b5c3d68eda868b01941c083451bd2079464c84e31b1a07bc60684c50a4d138e1e286a505b607bc2038c0d07363b6c20ec283083a1cfa1a2c38100ca07943d7834509c637bc64f8d9309a60a1a271c1ef18250d161e286a505b60db42038ea11bde327c1cd84e1068a0a0a26ac8b509a74be41c344c1898212d2262c7ff10161cfc76d44c183ca07bc03284c11bd23acc6068c991db6130e77e8cb6898313043d78eb68983137c3d78c9f182637bc05f80e7089912ee64f8def1d6e0ccc6c944b7896e030405f8ba8896f35ec05e8bf8896b39ec3d78e8087af0f741eb8e4a846f0f741ed8c9e807300e411b420180720802255c0390be112a601c87ce89471ec43dd8ede89371ec460944998f623ada20ec41d10190db616d836c892f0d7404144658dc619b43ee4331878a0cc222ac59f0e063dda09dc5050275113691e814488931ec476d443f87b237ba1b7c7af06dd106e358841a886b0b6c10d4421859632b2209c7af0f7a3a02206ce7f08131edc770436f8f723b7a1b6c6a506d90c863d987af1db9072e61e82c7189d05d62dd816082871a0c090406596d2050c5b382ef00c9050e3d88b3703ee01965b48b630f6e2cdc0f2840d156210245b38b630f6e2cdc3d98b651f162d641e4806515e62e8c16d86a303ba2c5c7ca8f630dea0ee41b78155164e0e6c40182e504fe211c7984065958e0fa42068ab1035e2d8c3db8b3708122d9c60b8b4f07921ecc5b28791077a030c11187ff100a202c4198b4110820e040328db71605019601c838100ca247c12180e902ee0b8c0a18321162e0b9459381751f2a1fe416181cb041e0982190c3c9028e1c5c134c68306420834134440d96c61edc0f78b3688132d8c3d78b68880b1a8c2ea81b5244e16dc24284ef2012131c31a81cf21290dbe3518161233616cc5588e4116b10cc616d8210841718d42194039841600e42cd833108122a542e1879108aa20241b78421182e296c11189cf02c216cc2f0840503e610fa204c0390f6610841b78c1714c610248de85b30869102610580390b36102420686830d46104a21ac435007110fe01c891d0aba24aa21ac55d0f6629ca210c421066200e43dc87af152910861988039151e1ecc54d440f8cea1b921b7c33100720dbc3df87b715290dbe1988039145a1ecc51c4331889a0cc41b78a9b0f1e082c01c859b035e103c206838103e624dc21a89db0a4e10843ff4435841600e42cd81af081e10340f2808312ee11244fc436f866200e4226820b081e10343d7922f08aa2034404838103e60dbc1c389d503ca020c4b9828713e510862108856866311347c5843f1012115440187a5086a0cc42208a0a866329cc10580390b360cc42ad86f521ca293a22ac20b0072166c0d7840f081a1e442e18572887f11347c5820b087e305c5298223138a2e8c500827703e6247221fc20b1c8210fc50581470ae216dc53182230d46276a210c5c5084110fe10580390b36103420785c3035e1e4442b887b1c8211347c58409182e178421f8455080a126c341814703e6242a22ac44113fd1136226820b0072166c0d7840f081a28e43c885c30f5e215c51987ff08aa119410585b3219e076c50d82231371115610580390b36103420781af10ae1ffc22a820b0072166c25282cf13fa053c22d4455943e390422089fc88a7084c3c286731e1a01aa227c2f51185113601c87b71355110642881470e2e0dfc08087450f0d10fe01c843f14ce28042ab837f0e2e3924521443f807215442ad8a03148e0dfc2ee44358072) (ReplayFast.packedGroup 6 0x73c21c401d80f60f1416d8321000205840ee805f1e4e00741cd8f5e803b101c0cf83ce8003000400ccae50f5e2b8a007cabf1c822a7a000c07b00fa0a94000800f0106067c1e282d30642152c3e281050031003e04183ed05a6091c1e28349001e196404084c509560c84410854b003a1bbc6da83aa800301ec03e82d30002020c1f68247078a12ac190819f027a417a021d1c5008501f603e82a501590a062d8842f0a5d02b6070805280fb01ec0f785bf03ca0a940568eed002601f402940ad815a01ec152843900a501f61e286a303ba0a0c140839b00fa101a21ccd4b02c10e9e05f836e86233b047748cb7183909f66fc87af1bed014e13e87b300a509f669b87b91a7108661d3854a818b034482f40ad818a01ec1e284c90b7e0794009821909c201c484291dd015a09f4363847708760674142421980f603142df81e5002613241e2821908fe11e43638675087602b40c48284843301ec15280c50b7e079410c86510cf217c40f78eec843301ec06285bf03ca004c26486e525661a8c020857a81ab1ee476040c5818a16fc000807b078a174410c840703de0e6c1cf86cd0d8e227c141862d009e073c06a8513091a1e242c8421980f60f142df8321054a0412062c07b078a16fc19085d1054a03140ce854b0976151a062c07b0b7e0a941e280c509ea1b240828407113e0e641cd8283009e174410c85f70a2608842a3854503322b4210cc5d1039e497410c85451f8614342f14105833e152c25d905e818b1b94351847f020a2b642a6857b0bb6118421c407380e60f141888406816f0b4c12383c50189000600080b70d0620b22fcc6ff192917c63138efa8bd317dc92f45dba40a4304085915089c3079460a43a78a261d3a125c5d1049506460c883a6818b0314270827e854b017c2f4866d0ce619dc2ed80090c0a0a942f145e980f616fc2ed878b0f1a4afc1038745113e18dc00445e380de156c2bd45df9e2a0a0a2eec5d90f19176e1c0807a898b1e5426280728bb311dc025847e854b0a9410987868b7f0b6c03d404b809641a20d0c78b08fa06842a545af986a1ebc619459f99a61ebc668459d98ae1ebc62a458d990a1ebc64145899bca1ebc6f345839bae1ebc6ea457b9a221ebc687427d850618cc13e44c7898e3a4a09ec5890de20eaa03dc07b03b615dc351919b0bae04f40fd407b80f6175c08441739b961ee46e4407b80be01ec0b9807b1a0515ce2eb82888ad738343d78e0a80f7175c9088b9103f601ec908454987b60b24334828689cf139c73245418bae14fe49f81fa8a6f39e42ae8e8a814316cc050453596e615845a5452d8ca611fa291c50d0a9111263a284488a434584140451b9cb62f747208dfe89db121427784cc89c3013c8e44195963a138202fc5d103b61aa40ee85770e12017c004407b90e617440ed86a903ba15dc3848009039e1d14336865d0a9e01ec0ca929a885313bc2e8867708521ab2275c7af1ced139e3d78e6289c313845ae41b7836e1bb218cc35f063111ee952854e819306240bf80c908f502be27a80ae87ff0ffc64944e589ca382474487031ce913969008e0b0df6380a10fc5bb0e8a087a271cb730aba2d821e7c577079d13865b887031635135e340806a898b1aac34c806a8977144c92e44a387ba0f9c83e44998e8a152a224c50d04260a94217910e887f144c37943d79fb2417a068c18907ad032606480d0884331f43d78c7a87ff1c0c37d8c6287af05fc01643c7878e2dcc3dc8b74878f1ebc3d98b70867f0cfc65487b919550cfe3d787b3194d02be05781890fc10ca619487bd078d0ca659f87af16790c861f58fb2857b0af469687b31a510af60e981dd01b60b6c35183c917463d8c1cd8d6c84cb07bc06dc1d305de036a11bc1cf0db507e61e8836683270f44351832903b9036e69380db03a629241ca83ad0b6e1a843cf81fd01c2019427780dd148a02cc02891e901fe175413781f90f6e304c64f8def0b36064c81941f997c631d46e2859b0386064e97c828681ff121426381f881b7036c0fd806501b608dc25b80d901fe1edc3df81d31d6e304c6c98edf09be2744165825d100a037c3f8883310fe047403f82bd049a064c0cc817b10de09941eb8e4b0d0608741af81471c350af621f8def043a048434181471c360d7c7a98e4a846f03fc3db87bf01b6074c03281fb03ba1bd40ed85b310e60cfc75b8c131dbe3b2426f80bf13a22e8c4028e1b0fe20abc08d84211c9503fe06d81fb00ca074c73380db17c6137c1908e810f6639f411b8d63070e201443f80d9017e175415e819301fe1b0c0cc83ff0d06128424184d687ff051c4278e051ce205542ad90df09ea3972132c34704ca105c1068058857b358c1c387ff077a1e440d78dc5057a0f9c12188a704f205dc06f8683028e38141728f531c5d08de1e886a303ba1aa41b387091ce2156c00481cf1cba19b423540db83a6019406d87bf0f6e077c2dd81db07fe1b0c75b8d9320da08dc64f8edf09be0b2c06091e31d9208c42ad84491d410ffe2dd81db0975036e0e985bb03b601947338d6309be03040ef8c75066637143618e810f6639f48f18e71093221ec405884101be156c1198e5c802f21ac06d801720a60ffa24dc709039d12668f1919b1ce21a0c1a38419092a3972224c4f5144d0bfe41883af07b2090c17f8f7881a3)) (q (ReplayFast.packedGroup 6 0x217c12f40218ba206dc01042ff85b216dc35085030d4e102c3cf42fd99be0b9467642eb87d205bc39e88e7107d0b3e6b28be50bbe06bc29442b982de0d042c7402d897a12fc218848900590a7e2e58f38837b200463f81bd0ada0bfa145c83d23d908061008cde84d338740ecc7b51c41071635182dd0c0207720a6c1430d460b7440f86a903ba1c242fd41438286053440f81c503b215c46a641d984d20b6433d837f0e2e051c0ec869b07320e841788101031a226415c426984d2088c3ff880b19be33b42208f7284d307b42b88bca838b32ec0e281e3185d07160a6881f1a661e4417c86651f8a16940618c7f0ffe202c79e81b1075e087467682e50612163c17e814f1a4e0b3c68f416b85c60e2c1e682690f4105360a181e307e207b440f8379027e2e5c0a68e211a9a3184061816b0c1505360f683790c662e5c0f183f1029a366461f8d871c8205ae3ff880b168221040b680df074a0b6427d86c50d86108a0a6c1ed172e078c7e583f11a661e440a683fb0c1a19220a6c1ed172e078c61781e31a661e4431983791f960fc416c8223043a1ffc68f82fd10160b8c5a0816d074a479c11a810109f643a20a1cccd19760a7c1458665076616940d782eb0f220f6416282430186050c0b5837f028e1a0c1338529106a0b8c3eb81c5029905ae1b2866482870a7c14582eb0cca050c12183b307b205ac1b181af0f22078c1118ca10ffe202c0bb832d16810d9616281bb07b219820a1cdfd02861ed472642eb9b3238840f68c1905d6050e0a1814685d736640f68c19058a39441ec8ee506c60872145c29f05d636646aa81ed17561ed46ca81af06be0b943c883af07b2078c61f81611b1a100c6c38e410ffe2004405817710be210414583fc85d70be414f83d9058a197c175879103c607b47d383648ccf06c415f8bd686cb07b41b242eb83da306214fc6650cce0a7c6cc8d4d027e0baa14fcd33053e1ed4334813f0cf7078c630429f9a66090c16283d90446087409087b50ffe0d74341880b053e210435880df0cf604fc66f467b9c3a0f3427d8f5b24ed199e65d83d9058a090c333466983c63282333c6490f2234ca332c1ed172d18ce1bc884f0c663cd2330cbcb0cbf3f1410e4365807a2f5a184c5a5018631fc40188470fae0d7c17283091e32087219dc3b90fce1bfc7a64245812200b2100c3651a5d05461e0878f05ca054437c83050e021f2c19d82450401196e7928e208cb3037c1be45df9aca030c5f2449d890612720c7c66d031e177a098c7dd0262195633686dc8c7f4be445a45f7848617da2bec63f0b1d15d6339869f0dc90cae2e5847682c30b94195406785b20f343d192770e421c440c681010dc619540334073848e0fb416d83c502c21a8c0ee857d00e635b2191c32310190da60618369044515c62b885750af2466201ec3d906be0b9401e825e8c931694061822704390afe162835f05ca0afa305c5a5206515362798478832f2d4c7578d7f032e2ff21d8cd8123d62d521b9c7af19150bb664487b31919097e1d883d904bd04fe1e68717028e0dcc176813e818f0f242d991bd0f461a6c347870f0a9a031a2edc60b0f5e176a209c4131cfd190e74087b31cf918fe40988e9107d0c8e40088d7064518f6557822315e118ee5758223155118e66f68ddf1f1637aa31bc6b11eb518ce34d868f02cd0d563c5835706aa19b4440462d8c5a35ac3de8d9e8c5b1edc3d78d6882730fa440588e1168221040b680df06921ac409c87aa8c47144c4614621959a1edc560461f959a1ecc564461b8c261ef460f46199a061efc69b461789ea11da040c617010235aa30bc7b70f66359a2f1c5e30f5e1ecc6cd461595d61edc57d44d18d861342270c6c109c1134607b84d0884310843db87bd1955184e5f487af17d5184665487bf18f9183e5f587bf1839183612091d289a313ec268460b983e1ecc60d460995721ebc55b427d84fa1ee43d98dfa8c0f30043d98bfc88f7360c3d98d7e80eb0f940eb81d501be05b4268878900ea11ea302cbb106662ae2301c1450446367a300ce910e2217ee27d81cf0dc1052611180c3029117de1df86890f1e088c06187ff100a0c4c0bb883310510c8e1e090d5028a053c05983231eae0a0a2f8ce570f7239522f1cd9d0f72367a2edcc1d0f72307a2dfc1af100e47aa24dc1af23d60ef4403424989f60774354849b049116461f387911f81153e27a87888a9b073c270452fa00e3e2c80d401d8aee0072275c0c116f10df627b815c84370f2438b81471746086c1be8399027d138633786e2898b131405f80c1173d131640d8aa28147028c55c80c315f5057e27a815e84bb0b2c12e43898f2a0e220c9cba303250af600082bc889f1d0c227428d8ef60a320a9c5cf02a509e61de827889771c3c38f834c89570f641ee8b0a88ef0fa423b447b8ba211ea23bc5d1101623840eb81d501be05b426892a50d622b9c2a7415f8ba619dc267815f02b9032e1e680cb0f4510e62758e788757166c2cb8bb8869b073c26842d39b960a963d78dcc815b02b45f5423f85ca22fa09ec3cd0e421e82082c3bd035e0b941a640ad8f662f9a040c7bf1b3901f669e80c11b8101ee8258dcc80bf214438d806a803b174411f905e8003007403d81690001007603d82db078a00741bd840703de0e6c00080e10d46077474888890e22) (q (ReplayFast.packedGroup 6 0x175c1918347021207141ea4347801a0f542e284fb068e400474584770ffd0d1e3d9834687ab00041a04323801a0c8c0f6834181020ccc331432383da0af2169c02705a61efc3db8ca885a7009c63c87b318f90b3e3de8408854b21e42b942939b3a15746c542378a1a174427b809d08f210ac062848d01e6133a0b9c5d109e21cba0adc17302b608dc6d082931b5215446d38f8b1b5e1ebc6d8429382b605cc11b8da10702009c62385c51b621ebc1f48daf1f16305c22f81f31b4e37646d28bb30002131469d8c7f0ffe202c0ea81d70ab605b406f8da304f713d40ae423782e60d020adc17302b636b20b9c2d306fe009c15283c3046e07cc5d1833105b610d400082bd03de0e641cd83d520da0a440b9904f0f5e315c6de8bc50b1e05bc1914237859e1e6411b8589025b29a413d812c846f0b3c11b87af1a8d08de16787af059e12a40f987991616149c40488df0ab6160c87282370dea0a4c6ee423787821664872867709fe1bd438d870d0f3a1a0c11b44a983de122e3d78bc48717037c31b42cf87860e2c0f982cf0b36122c6a28dfb161247ac3ff880b168205b42548de5050a0a42254c1f306fe145c2ad904f118a160c42885d1039e02ba245c7590e2e3e2c22090e5091618e42ab8dce891715442ad8dd0859f07bc5e18bd50e2e110416790e5177a154c5db438b98aa1c5c7c58c4d0ab6439462542ff96123e2c58042cf97863e2c5dd42a5859e1ef415242cf85fe129416742ff85a60b3c1bf87171c920bfc6e1855b1b7d0d8e1b18afc859f0b3c6e542d3804e0604169827d0b8a07bc0f984a507162c1c6f185510ab637ac15e8dd3091637e430b87fe87171574178c7b31bcd0b4e62987b318ad06060c0838b1b9106063df87b31b9905ce2cd8595177504fe16782d280fb2e8c09f402783c6009c178807d03ca36820adc7b31b6101f60f28dcd030201f43d78ba31b9501f60c0837f1b9a2bf40ad8dc11a7a01f40ef8bb50f5e088c6e588050e2e051c252887f0d06370c72481591b7d056e0f2817302b637320b9c87902e5122e5e083871a8506066e687b31b91056e0ad87af1b95009e0f1802703020bc400081e50ad6381421c81f9091315447014181804e0bc40c081e5161d060601382f103be07946a48bc7058e0bac34184390ad6213c70181810aa238120c0c5d50302380426f903b01be156c0af8dfe887338343d98e08881f33943d78ce2854713fc207402783c60bc401381e50546198a1a3c55d1cf10a8e2eb82a3000204245778fdc85470a8c2eb810901020f3452484a5058e0bac006868309be1e8493b813d20761c440e780df1fd213d47ad402783ca0bc40138d0282cb14b43ab402785e20a8c3c883e7004e2e8c2b9402786fe06bc0138aeb06520ef412188790e2e12940a38b331c922cd434180c31662136c20c834710f6220c0bb883702d5009e01380db02ca12940a386830aa20eec6b0416590b218b41218387017a0b1c402883304c2083453485510871009e1bf8093030a2144220849910b218b4462806b04860e1c05e82c7039e201417588330d060984245820d0736009c0b281c68547079415144318aa2156460342a38546077c05642a386fe077c55486130e2e056c25281471c922f7c5f08ba317ba0a8c4528ba101b23f9420c80c121f21b5c88344238aa2155c72d440b8d120baa1ddc2c705d50e2e3db8df887131afc2428389039e035c21788ce86d315642ae8c0285e3078c17843658f6e1efc71242f185e20c9e1fc87b70c310bc61789211057a2e8c0fc87b70aa23862178c2f1064e0d8e3db8b0a864f0bc49088327069f1edc58f432783be427c1fc815b028e1a0c3db861502422d5a178d21105e20c9c1a0c7b71b610c9e38b837f1c92129417fc7b71bae156c6f342f1a4220bc43db8ce485e30dfc0ef87170f6e12941788c0b1c92156c5fa42f1828e1a0c25287b70e2e0dfc16482eb1b1639242ad8d7685d7090c13c42e9983e367c1c38b74859f1edc3de8dfa859b1d0c786429186fe1c7416690d10f0e1e34178866d0ead03a62e5879107ca090c1db82230ffe202c47081771682210417182e905ce05b41ab87310f561ad4359829101d10ac68da84e90db9058e16f816284c70eec3c788d704c50a6e1bc81aa851f037c1a7416399fa053601e92128287430422b90b4819f18bc8eb86ae809301241a940cd8cae01aa01ec03d0d4603340f98cfd029a3452066c0cf0b6e0a6a01ec03d079a29241b1406789f63d6c27d80f700cd00f665d8341007a050c02dc6a10b6e1e7c38490cf0d4e140c7958a45039e033402d86da828707cc70381431c2500f60f18341007a002c398884f0d06433c0b1836707260e3c319840303da07cc7d3828f18ee39a473d8e3105ca0ac46e382d91f8a0bac3588b1085630b941f48791076e090c2c88327059e20341488706851f07cc0a18c871d660ac4721403d83c60d040f98d3306c616dc0fe86a105fe1e7c37a828f19fa1e441b2803d1b720abc6f0403d9f4e00f467643659706199c5df428f86820d8c2db86a10f3e1bd4524838f072207f44ee8b970a06347c6938e410b42055428588030f4a0a3c522436383e633f40f981431a29058e0f98e8702863af2075c2f302c61442074c243076e05241b488410d0e083c07580e909510d060f988248613090c1de8148836f) (ReplayFast.packedGroup 6 0x340f68c1d01ee019c0f185b31952076c1ed808104461ffc405923906fa075a033c05b01ea1edc3df809d01ee175c084806900ce389207bc5c505b901a607a87bf0f6e016c04e8edf03da30747698e410ffe202c2ad8ea703c632a41ed80690cb2075a07ac05b0bae042404e864301ee00862db87931e56121407a802081ef027402d85d7021208dc21c8067814203dc3618066846f027402d8643049211dc11b8561205511de3d985368493027402d86430bae042474581ed03c631e412485b303b640043ff880b10822d041bec0df02da14342d984fb06fa12ec28c879e8493016c0f18c791d1607b45f3809d0c8614cc0348e410ffe202c42080df0ab60df481541b79ac2156c6ae405b89a2016c124857280b7016c3db809d0142339402d87b719a6016c3db8cbf00b61edc2e987c703da15cc2018cf3173a06dc692405b8ae609242b9805b03da027405081e323ca177c62c8bc71a92380411187ff09f611da2efccc3196233dc2e987c70ae607b420184a319ce090c6818cf9171e1e4408245d3813a174c3db8d2c8ba7027467d45bb9c820dbc6c280c31d5506de1af81b71c81165663387b318c5161e61887b3186915fe3c78f78813b07cc04e455397121ebc5c3453197361ebc5ce450f97b61ebc5ec45078f6e402a04ec553064e154c3db809d0a0e155c688409d8b2a15cc2d9884f0e2a1a6c005868f0a1e0274724852d0a6201aa287c5950ae616cc867884f0e2a18cc00585390a3215fc2c3850f18d213322cac5530ae31edc2b6c5511a4915ae2ab85511d35154e2a9855d9a061ecc67f45538ae614a42d985390e2a18cc00585530a0e0274724852d0eae14c628781a50a61154e29c90788a6739e43d98e748a53154467c41cd86fe07320dbc801036d14563c885288a23140c7468dcb0b2238d2281c78f0f5e37347e08e3689ef1ed465344a3894637341ef8e3685bb078c654424985ba0922062c5150189068633881a0871313bc1c4402d8b6200b2278c3f122fd01ee823807a85471a74151425987b609620b9c3c91b6d04b629c812c81eb03d40b9429f8b8a0a7a275c7410c4513a60ad8daa81430be405040af8ba202ba24ac3d11ebd109e8f1849482f3109c22d836f029e02cc0bc85330c5e134a0bcc533113a143c3934137848604da034ce410ffe202c0b6818b02f22d0403441798b8a05e2071c0df0d62223a01cc0e301ca00e20d0c7450341007e0d2801e89cf1e4459f44db8246117c0cf849889ab244c06d425987d20f946e6417d89de0962075c17d01d506fe17281bf0b1d11de70284771c191116322844489a7263493e41858ba6061486444bf95f6137c6c144a9929e009a051c0a316ad10d66dd8f8b1b6510c65ec8f8b17a1104e2aa8b728817014448a421b97aa07ea0a3c1470e2e1e3436a821a8813134c45940cb8b76466c34780ca87af362c2a88d9287ab35842a88d6287630dec6db436988620da4607437389d62dfc61d43479a4a157469b43418aa2156469043238b1e309a175c63d16990b4e31d8b32854b1ecc572421997122b348f58c4483971ccc679419789ce1ef43db8ea882d7186c3db8612829308642a3413d98de1ebc63640a18142052409680a102b6009c09e81ef03e6305c252806520da05ac45a880d1002065c1c38d851b26156c3d98d711b1e1c5c872419797520ccc5fc416b987a2e040e58c9f05d61ecc3418147193505260f982bc827b07cc0e9412d814205240f9802702b604f41bd800102d607bc1698851025a23140cb82a515f21ebc57d42a58002171445a880d10020a943d78d890ba2073c2ad80af1ae90a9605186030c09065e09e816b00020b4c1bd88c510a20f942e283330c12088c3ff880b03ae075406f816d039e0f5a0b5c001027a0dec0f784a50882065c3c887b3054a32f42478441000248ec1f281b104860ccc11183bd0ffe20140bb85d1106605ac3908711039e02bc5a142a5854a2ad20cbc00105260ccc271413d86f607cc0cb813d067e21440f7812d118a0c8c3d78c950ba2073c057855b19050c8e5c48cab159a3114163840a827b065c0f981ef094a110419187b3159231045c28c93058e0bac34185d121d604f438881cf0ab602bc640432388821294654855d192d0a961998bac832f07cc000414982921714050815b03e60004152819703de401c17687af16aa2ffc45a92f907610bb61768c00832f07cc00085c503de1294220860705da1ecc0cb863f16a50bb62e28b5709aa360a152c1f300020dec0f78c17054a0b4e2e285db0bc613541e342cf8be21ecc3d78e52858b0b143dc87af1da50b1676a87b31da1035e0e780d6829302840138148848b121c0354149858a052204bc09704890b161628c8d08820dca162c37b054b231442881c58ba2073c276414982920bb206bc6e10dc619b406b4149982e0cfa050c15b0142036c0a481c5054a07b416783cd0e2e2e8c3d08683058a1edc6c942c582421edc60942a5854a02840a481c50f6e3ada0e2c41306fe1c5c2528e491ce2156c72e4149814205243df87b71dbd052632180a18bae0284220828881430a940ad85d705a60284006832302121edc3078149038a0af20a4c3b3079a0f942e283410102090c162822302921ffc34184fb101604f43d081d70e22037c1a640a185a60a940ad85d7068e02840844347801a))))) (q (q (q (ReplayFast.packedGroup 6 0x7e143880d10020ae42dd401783de001c00781e50b0e0a1c00b880d058e200403482771969005e00b806880332eb43d98bb0802f0a1c40688010042166c012836f05da1ecc22240158b3e0794003800f03de16bc143880d100200543d78b9b04ee346200ac287101a20048038531074e346a003c1ef03ca005460b800f0042005c0e982bd0032167400f85c500861ebc1f48d45070e1ffc40588e1168221040b680df1226001c2e886b10b061eac2ad873125721622021c5c50f8e351c6de838707c21ffc40581d503ae05b406f84290ba2244c2c186bb0ab6162422492b880331f1c00780190aa6143c0d883e5050e0b9440680430f5e16445d74043983e15fc5d840198f8e003c0d7859b0772006402187910f5e016c3ff880b050e04f40548c4280b747ac7208d8880870ee42cd81af00b61ffc4058287188a04f465582430085016e8f58e411b1500661dc859b0f8e003c00c87910f5e0f9c02d813d18860b941be405b8a1a16c42cd800f050e2034400845b029e490c140870b038900661dc859b035e1f1c0108019188a086409e8cab04861ffc021c78f105d00662d883b90b36003c0108287101a200446b836f08b60ba4059814f24861bd403a4017982e006400b801f89162f0a00bcc170032007c00b85510b11007e00a8c1706da155c2c140178b36305c00c859d0b8200541c0800f0042005c3d783e91a8a0e1c3ff880b0b1e01846dd40178042351c1c387ff1016163c2ab8dbd0b06114c00b4019802a305c0078019003e154c459880d0aae010c1b68bf30f5e2fd2021c8d70362305c02187af175e2fcc163828b0b22085433b84ff0d62143c0d386da8087307c5d88c0b17ea1154163828b0cee13fc20d401f982e401400f853900861ebc3268409116605c46c44043808610242a88c96808715446c54019982e14c400a8c17001e166c00c801f878a0b6c124836d0d4a0e6c14180b306de1ffc40582870aae163200cc3b9182e003c01080190f221ebc1f38043188622cc40988e9003e016c41f81bf0e7a028e14a8236803f305c00f8c42808710241dd8683002e155c64140198772166c0d78c17001e008400c8c451b3e22cc1f2880d101e200446b884b06de116c05980bb016a010c6ad816f02a201d62b7879c8087311400fc59b002a17040108060803310241dd8683002e155c6424015982e003c2ed827d002a079419f40158b360084143880d100247ac72085e3058a0af42cd82f9050e203440081790aae010a007c00f03be005400c800f03ca028c01085d70d1612140d783b9003e0d3472087ff00ea1e442a880db057a1f1c30a80dd0153090c41740758032003c00a81e5090a028c01085d70d162d5c59f84ab00ea036c15e87c70c2a407c06980dc80eb01d400fc485077206bc01085d70d1607e442786330c2a1a0c06e8243003e1e443db882f0ffe0b4a00fcb5702422cfa00ac0190042175c0fe8c1714921a8412a80e1090a1a2c05183ad109e1bd430a834d0aa2090c06d80150f8e037200ace410ffe06bc15784e7105d003e00c879305f200842eb84b7001e1a2c07481b30246478c1e9919b172217fc2f985fd0cda0d3408283f70aa2036c22f801f002a02a47dc410586f203de0b3878a81d3003c07b40a380420d8a03ac5510699003e0f7801901d23e2c010906705f201d45668abd158a0f9c007855b0ffe028c561407581d2008483380190f3201d45858aa305fe0fa4720855b0ffe2bfc051c8e1042a1cc43d585510d6202bc03240758362008425b80e900323e2c1e483f920ce1e641f2830900ca0af43e380a3020a2abc5538aa10b2220342ad8aab09ea01d2082c79107ca06c41dc81051c82156c3ff823f105e090c1958aec847f0cac5914105964a2bc411f82ea8147008406c875916ae2ae45b087c115f6028c597855b11da090c5a588ad020a19dc3358f488613006407480211f16154456d40e983de008400c84b709a2104c07480650612138c3d98ab516ba156c7208b490ffe0cae27a832a861300845568019096e134420980e9057a01940d883c90b6646f43d186830d361c3c18484b90f221ecc55a8b2b088a2bdc1dc836f04863d9225cc1cf015e14d2074c1ef01d1104e010861e81d30f2401084bb01d212e43d98ab516ba3f4c59540e980420fac1ba832105b603a42098b6089770f240b485b31e5a12ea268c02116161ecc58344bb80420f9418484b90f221ecc57b8b2b04860edc0df44b996e60504597430980420fac1ba832101d20b0c5ab8ab906122bea074c1b100421ecc5a98927156a03a457b44b78042419c00c85d703fa305c35082550d16188442787130e1209641a684850aa2390406d87ff1016075c06f81cf1225121601090ca869b008459a87b716c103760108b2f0f6e2c82030c5b10702121427783eb0662114c06e84b901660184217836f0ffe202c0ea816d074a0d32229c691034e383c229401980420062145c28701ce0f941454477a47a0dba1bec2430b7d06fe0d881be85bb15445fb8333174d072625b81c917510ae61dc808d081209b67208d7884930f1416d8f62846f0b941f082b881ef008413640f5875e241204ecce50f663382034cb9d0f662e62033ccd30f66333a02dcd590f5e356a010c1f3013a175c02d810901ea1edc3df8edf004203d43db805b013a1efc76f85d70212) (ReplayFast.packedGroup 6 0xd741e282d500420af40f284c106420cfc1e385db059e166c0a081610b1e3ba44068801196e0dbc06a801781660a82007c6c30d59002e00382d700a61b0c2ab84b10af5001e010800700160af40078181027e07e400b87b70aa2379a00bc5511b85003e010800b057a003c00b87b700b21a8c0ed80e12336164c2d98b9d0592154475884df04ee02fc012880108ee325c42f80df003e3d4c72340178042002c15e8001000e01640ee86a303b616cc7ee86a90e1215442ab8e5b039e19dc235400b8016005c3db8cd2803f0d7c07a4017800e002c09f80170042007c8f181fd024601546e1855b1b7e068403c401f801e001c00582f7176a02f46e6813f002e008400f80d91b82137c01c8dc302aa156c6df867709ea437c0d285dc8073137c2cd91eb100a21fc3ff88e1101602f43cc8021109e100c31984350d06036c250883f0b1e155c24186b1189236fc2ea84f50999007e003800b027e005c01090cf1b8615442ad80db085236fa005c0170016001c00f862d23c6003c01c87b7075e077c622854906ba117c1eb4039800e007c316800b03fa005c8f18055024635841ea855b0342357200fc243001e0b1c0058017003e1edc02c81fd04e2466c09187130d061a3c336803903be478c6468c9701822fbc41a885b02b2109c6424039876e0ccc2a4835f020a391200fc00f0016005c003801f23c607f4138919b02461a3c336803903be19b4639855b18e213d42ec403984e21c4c0d88287066620347378591020a38aa00fc00b000e003c00f87af007239b419980608073002c003803900c3077c2104039801616e400f83e70f22090c00782c7076e005c003802103620a1c073828b101a204435888310a2220ec2778379053a089446d8683034e099c443835901660e3c7ce401f801e002c0dd8007003e39bc1999266803f001c746800b0376005c93385990486003c1638007004206c412c828705162034358850304c61f1c34180db0aae02240cb400b803e1edc00b8007001e008401c862d174201846af8acf0b36170c26f82770ffe238405f83b9035e0f9c3c8802508ee30e406f8f531aa220bc14b87ab107e1cc406d800b02be06da030c007003e1edc01c8ba10c5a005c00780210d420d0c12a90cf072a358472087ff10160a1c0218c388073007c1f387b70f5e1e4400b8007001e00841db82c7048600e40b5806101b22f7c26f859701820ccc5be807517c201ec5e880a9105e3d0427a855b17b902a63f6811b0ab6037c5ee855102be036a03dc0210f8e01e62a880da80eb0edc427863308621a0c03c4061800e00e40b5801f0f6e0084350834304aa0e54030804316f901860108bec8073090c00782c7076e007c1f387b70f22005c00380210bae166c8f580bd077616fc3ff88050d06080c17282e7101620e43f88833050e098410780610ae6213c0fd80751c5638b426f855b08ee00e408e407587e60de40c18067851e3d4a030c007004201641a18255072a309c021c5b70085007e007800700f6008402c801f1ad62ec41d783d90b3601846c184bf04ee02fc01284771002311406f885f07fa3d4c1af8d5a80c3001c6b580170042095486786f51b160abc2a88d5b0f8e036a00fcb9d0042018406c80590f32003c003807b002e1d642cd91eb07762004341885f109e019c1ec825f06ba0b8400f4067817a090c1db859b23d620144198261041e1fc473787c11cf2137c4778477023a1f8c072855b011501860078017000e01ec02c806104aa1c2435390cf0042019c0be81cf1099019e64b855102fa073c26a406184aa1c2452483930d4e433c35082870516203435888010d2a0e1c0358c0b0cda156c36d84ff17e901660038572802f001c0c080070102175c084800f002e07f4006833300b21ecc3db81df18f101660ef8610808717540be80fe802f003c0038081002e02f412182c7076e166c8f588051066098410687ff10160a1c43f87f104f21a0c0d780210086003406c84df08ee047406f807f00b21e443d987b7105e31e47a98e3280b3166c2eb81090c223d4c02c80611d1639541ec80d280c31efc71b84110a6501662ea87930b6649dc3cf838f07260e5405887f702f6066402c8417093a0aca021c017035e020412183b70bae042401080430f221ecc3db882f18f238cc0be8f528087175c0848a49072a16dc12a802102fa03fc2ea8610802f02b43db860e802b0c9c2ae400785f2008400a8017000e05a415e804300b70b6c124839b0929010e2a882f11bc5001e0f78043002a07947c58017000e0eac01083c9001e331c2628b8d04ee1ffc405805b064233046698c2319923f4c5a088410ab6332c0b680df04f6331202dc2770ffe202c26f82c308ee037c6698c2319922d042ad855102da331413d8cca8087005c033401f858e090c05e90f71e66089a00bc0150792001c00782f9002e0b6c0b48175092a0e6c2038021057a00041c081e5003e010c13b836880871ffc4058287191d007e2a88eaf0f663ac200bc1ef000e005c297800f03ca007c021837316ee0dbc3ff8c21077206bc1218c35184a1e444174043803e005c00a8f8b000e003c0108287101a200402d82770085016e02d83331715016e0d882ed174a16445e94043870e09b200fc017002a07940038f8b001e1f1c00f8c2b0aa230b200fc52f003e2fdc26f82dd0391)) (q (ReplayFast.packedGroup 6 0x8c60008e20845f000457a42238002365a10fc001187d086e0008d7c843300046b2420f8002361a102c0011b29080e0008cde83fb000466641f9800232ea0ecc0011755075e0008be48393000460c41c580022fc20dfc00117f506de0008bca8367000455941ad8002347a0d0c001172d065e0008d14832700045b641818002376a0bec001177d05ee0008dc682f300046f84175800232920b8c0011d7905ae0008ee682bf0004772415b800237d20acc0011b3105460008ea2829b052435f87e0823f1ca421f40a7814e047c7a341478f2a1e5c035413f9fa232da005c167001504f61c787548263063426b412d80023b9c60c8e511c420c64767412180023b9472883611c41028e39e83e5037e028c2be411d811600040fa814c8237090c32441138bfa0de40828747046a194427840ff800200f408440ed81da07c414440618002018203ac00100ea1ec432d40ed806a099426d80e481d303a462f86fb18c903a637e85f881cb07c405440e18d8e1f8206ec0011031035684b91ef022643da069c001185d0326000820119f902ee0008d0a80ab07bc02a407b80f6348c37e8cdc80f71bec37f8ce280f300046978d330e6a33b202ac1f100aa0a2203ac0011c9d00860008b3900422db2030cca31949015601a826500aa032410f854a80ab07c402a405b87fe329a02acb91021100d60f7801b8002016c0f880350002006c0f880788037006c02d81f100e9006e02d801b03e21e6403d401b8002015402d81f1003601d202ac00100b607c403282f900aa018202dc1f100b502d605a87ad0f6a340205acd390f76340a02dc00101762c6402d80b51bfa07bc7038e210f62387c5c881df1a9a31847e2885d035902d600080b503de35ca02dc0010176387402d800103b102ee0f780bb0f320a22065c799021102ee05d80c7800234c205dc001002a02ec0ef8c2f000233b40008fc502c102ee05480b584e2466c09187130d1e19b408240ad80023a1a054c0150143022c3da809d800234ba045c00119f902260008b6e81031ec43dd8e2480f72f5403a407980422ce203ac001072d01ce032868a80df00041344065800200d2030c4a516b5006e00d800107c5016e0f78e0680ab015400080350aaa2daa02ac0010aaa3872029c7b10f763b4a013c4470115009600080218f622dba00ec00119d900660008c04802b0004699400d80022b7a005c1832529001e7f08ac08003008400687b7004a0004003871706fe3924005844101b612942b5400d800e00940008717094a002c010837f0882392421180da800f002c00a40018002077c00e80190f6e001c005805b004a0004013819300a60fd401085d700ca003470a84df04ba037c24f80db0aa201cc70c4019800e000401380250016016c01081df0bae24fc039848901b5003600384a900030004005800718ce1edc62c40018bc2074400580210bae0094037821b004a01bc252800b00420034040800100c10036005802500de21e400684a5003a171400383330182056c00c80cb0d8201543db87bf07b60b2c76982310ab6037c1198ea680ab009400c806f10f2129402a80cb001614cc2ad902b0cde03b2037c0250016001c02d801923c601bc3db8e190ab6109c708406f804a0064003800b00b6478c701855b084e37fa029c00b000e014a032c00b000e2f1c3db8bce80b70d9421c40539a9e1edc6a44025801615ca00ec00b0042175c194868b003a12941a6844100f10076005800700420d3c587401980422fb4005c00b004a0dec0a3801d004a001c00c80270b0d0096012800b00b6007400381e5186e014c0f78b7a80a7009400581e5003a001c60b8c5d00a60f24260815b058e137c7c58c5f077640ec341855b01be46f42a78c5a80a70074003802103ca2afa012c01d000e07942ca401d801600741bd81470016007425280190682028200ec00b004a016c0f7801d000e002c1e480250982056c60b8caf050e20344008333070e2f22012c00701390076005800700422c7c3d98b1b00b607bc003800b0792008458f87b3163613040ad8ae904860e041f48791182e2c4c0d88aa501b20ef406182230ffe202c0bb8b4105c605b401280650f8e13ac24c8b0d02020cdc19691bd003a43d2012c021000e002c58f87b316363e2c2a88b1480330f0c1d8400b80160f0c003837b1b6e04b4029829101421544037400b881e001e00580250032008400391e3084e136c06d857119f2156c67a400780ea008400380190bae02243db856d00f5022600380210032022429480da811300842a0407b8a7e036a03ac021000e002c01280190bae01ce427871506ce0e4c0fd822f138226ea034c37902ce1492030c5071fb9009600a8019800e002c03983c9098207bc0308019004a001c00583c9098201cc60b806108f60b5c361817303ca067c1ba81af077209dc3ff87d7101601a46ab8c411b3a0b941f0879110820e3406f8241111d01a63d9855905260a146c94061804a001c361800b03de0f240b981e506ea130416b83b700d208142c383870ffe202c03087910f660fa44208cef01be0b9444782410b7d018681b834709ea031a012c021000e002c1e484c115c20084152400b8ae6014c00383ed004207bc260802507220e4c00581d313ba0b5c1f686c30ba213b409840598d86037c447403989de023a012c0070106) (ReplayFast.packedGroup 6 0xc8400c81e5037607cc006800f00ca048406b823704f21304124811d09d104860dd81e5078a0b6c19081f3001e003400c828f052a13041248291023b0e6c08e841c81af0f1416d832100320f040f28e4101ae055438187ff10061a0c405884702420e04260889f041a0c3c172827b0e7e0b12090ce410ffe202c152826d05ca1cfc7b8849702f104761e282db064200640f286830d4a047408fc1f300190476032811d01ae0a542618296823b09e4261825c80eb1e2c780818e803f003400c879900ca07240f280ad00ea04b415d8159003e21cc0ad401f8392003405682bb02b20b2400f885f100205142b281c081eb1d6400780190f320794084400f801e02dc0e4400f801e02dc0ba400f801e0a8405bc7ad0031003e19383290eb2003403280190f321eb411781090242050417286fd04fa03d40a786fd08220a1c1e0878f001a1d64032800f008e05c405f8cb70bee0c4c3ff880302b21a0c4178847078a0b6c120811c808f143412580470671003e0ad86c3001e00340b880bf06261a0c3448159016e0d2208ec27f041a0c2a07ac3b90619035e72088dd08a9030627780d681030e4c1c883ed0b960fa440588e103aa21040b680df06ae30a444740538182020416080530e06039460d8e410ffe202c07a8df70e7e3ba207ac4f91c821ffc40586c31dd2210406f815280a7030427280531da1020671180c101021392060c1f7058102260ad87ad02f101e60c5874b05ea4ae408f4019818e0474081801900ca01e41e886a300aa022416d816921d612541cd84070dea0d740d0820305fa3dc40d64089823a040c063801900ca01e402a80c901820b0c044824709290326064823f076606da064c3af0772075a060c11d018e0064032810300f201541958203003a065c0d0808b01ea023203cc0c900ca080c0fc82fd032e0edc06081bf03de01e40f28173002a034c09b81fc80f306841e4801d05fa080c1ae8381013a079419d80d3035a02341f085b30ffe46f43d1880b1092005403c869b0e1e0cf439f8841039e089445e81fc81930194161820303f20bf400e8197076e03040df80e904860f7c14d81bb2336032434181b10a2a005214dc1f90486065c1db801d03ca06841ef80d3095a02320c9c1ef01d90066063811d0206305c076811d018e006460b88b68033305c081806501da064c00c82550dea068410181ad055e007200ccc1700ca0cac08190cf00420e0c00c8751080a03748f9894f05c1064e60b808a8187040c061411d83b204740c941d9807a003206ec0dd0115030e0ec80c3043501be037823e837b06bc1d780bd03790a2e3d68158850700840fd425981da07ea03dc07b04b234d2138cc1b0dfe3022133c5ad007909663cc807b1a421c0c6704253846608be11887ad046d087601080da837f040c07681b301160684165821d07ba00520d9c1b300ca040c0768921065506ce24782530206019407680d901820c6417081fd1e6606cc11f83d9037d06ce04581fd04860c64060848f04a6040c06c82e11e660f640d941bf8406090c04581b38c920682061c1bf05c6030c0d941bf818202f40df422d8bb20942114ce6d0f5a39ba0f0c7b117e907760ee817b07ce02b20eec3dd07b2056a0ecc0bf018203e20c2c2c703f105ae3c8878f02d505f6274817d1c820a42010c1e7004102a60c285a1052d00860f28021015107060e489d102e106161d989d1038209740aa829681130c640064043880a010a010c7c7030a24fc0f381e50042078c032832b03b1009614982870f620a2a010c7c703ce078c0f282e905fe008414e84030049008649f81e303ce077c0d981af05f202240f282e90042110412c82bf055e08b4117402183ce078c0f28020804b00940c941d983be0034045801d0342080c0d683191c8203d692980f483971ec409640098d461aa40ee87090012073c32a4143828611a42338451216d050e0a1846d08b248820e3c737039504ae0fd803d0b7903f67fc852081f303e45d782ef03b103e607c8ba10f622ec207cc1f703b103a616b81fc819306840f080d280b703a402d40738b0a162c0dc80d10a8d006e198863304d202b407582e9055a0a0c00d81d70782169c03980c907e6060c4378f5301f2071c07e812b05360c6403f8045023202fc11482668193075c1e0827110822034400808d028a1594133407381be3d4c13880e702f6091c1f882d514b10006064807300010326174806501910c2631586310dc904760f9811c84031de418440018002080217ec00105f9058e0008162807b000401e42c180020b0201fc001007d0cae0008fc4865300047d3432780023dea18cc0010c490c26000843685ff000459442f980022c1217bc0011a810bc60008c5085db00046f942eb80023aea174c00116710b9e0008eb885c700045a842dd8002158a169c0010acd0b3e0008568858b00046dc42bd8002390a15cc0011c750ace0008e30854b000472642a18002394214ec00116b50a5e0008eac852b00046484293800239ca148c0011bc10a3e0008eca85170004766428780023b3a141c0011cf50a060008ed684fb000476d427b800231aa13cc00118c109c60008c7684db0004650426980023a12133c0011cd1098e0008e5e84c30004741425f8002353212ec0011c2509660008b18847f0004703423780023872119c0011c3d))) (q (q (ReplayFast.packedGroup 6 0x64c0c0c8910dd6059a080c6e9020249e201fc1d7236500de03f841708f2141401b8063007e21b43f18026807f01fc20b847d055246c40c087590ef600fc8d9418180fe105c23e82a9236218a423c80370da646b430e81810a2e075c8d986e9051a0406080872a83af1d8401f41d5833a45da0e7c6470c9e46bc14c9194838b0b7c0e281c983ee00320e2c1f701d3079416d81f9038a034c07480e703de07244d881a08393202c4208014838b065c60b80c6832f07940f7819705b607dc07481a103f2034c00a85a51dfa47aa0cbc1f7032d07063c6878b019a1b8a0dbc295036e07dc63941b7836e325400481c1192506de3cc81b7192d07063da8c96836f1ec464a41b387820efc07c41218b9e0032066c6e90199046603f81ad023209d4155812282330ecc05f85a5023209cc06f80e70b5a055c3618120835b0b2c65e90f302ab34dc3d88d3482a305540a882368327111c16e418f888e0b4a0c0c447084905d622382ce82db111c2214169888e10f20b3c44725790586223866a80ab118c02a415389ba01520a8c55f00a9050e23480548283116402a413f88ae015209ec45100a904e62258054822711b402a410588ce015207ec5f30225010e0828042818b41cc07e402380460312076c10301d904de83a84a2825b07b40c940af804202ba092c147042d048e09187b50f763b0a091cec10f623afa090c1210f6a1ec46fb41219bf21eec6fd40d588ba015201dc47d010613f401d40bb81aa02ec80a411d997e1ed465e410583d600f2020c04109020152080c03d00f900c601882ec81ef19dc11640cb81962dd45b887b51679032e0658b730f622cea065c7ad0f762cfa05dc1170222440a044c0cb0031020e23f814300a901f6032800c80eb106402ac0bb01ee399407b80bb04c60adc05d80f704c601540f38c7080ab02ec02a912501ee02ec177826280ab02ec07b80551cba01d40048e6280eb01d407b80bb05a2098a03ac10100ea03dc05d8263020a2cc42bc85ab0bca39642618cb71b7e1ffc405884101be1b0c2574055817603dc0828b3100aa203439f88411b7e037c07b80bb082a098a02ac0bb01ee396c03e8055020201d40828b310b42098c40091eb1aba022408080f70176200428d83cb06e20414598826300ea448c7318e8f028a053c092915d22c21a9428090ec80fb040403a80bb01ee041459881d104c63f4c2be85551bfe1ac404191231cc608ac03e410581ee4c5205dc1f7017504060f780f703e2098a07bcd1101ee1ec468740f780121ed404140d78eda1dd43b0923281471e1c263878a8113020c3da912521e63572041c08901063982044c1f702a101f672c813f18e101ae2199335081603ba034c5772229002e2e6833480131e6400482ef00310026004868f0d36041400585ad00121b4c3368101222a113a005c00b06ee002434d868f02ce3bdc7ca400b801600f4076400b807a07ec00486a3007a1a841bc868f0d360fcc0c1800b074a040411a82e101ad00261bc80a3001201a4354812103b615e42f5806b0cda03da004c00901460b6401e82670a1245e493b86db0f0204b2034c1210012028c03e8c170d4e29241c8838f0726121c034806a80fb047403e81230e26059c04483770f15022603e812102461c4c035800901120b82034c06905c1048e08e83790f1901f605181230af21a04127800905c2213c2fa81370866028c09185790d02093c1cd83a1233616b400680c30b2617f408e86db09b2036400482c300fa03a41bb81e5027a04e47e7819904760d4a09ec2030342055423b80e7052904e687090dd08c202ea09bc0a3023a11aa091c0a3083e49da08ec1210012466c05186730db219b4035812305c204740ff85ad0d0216042f341238ce619b4090806b0012028c8de90eb05ae10041bb85790ef60d541d0868082431c2422785770f3d047617083f1049e1a042bc879f24ee1e043bd839106ae060c0fd4009a336028c7ca86dd00120474090803d01ad048633686730146095452487090726091208ec0a309f21b8206bc0d9001a0374061837921ee07e40d9819681471e6406b82ef007a006408e86770cda1b1c3678123109e3e5405180090241028e08e879905de006412a8a490f02028c096c77b07220e3c1aa4121801a03740a580d9018643e487d90fd0926065a08ec79905de00641bc878d257e047206bc0d70e12047638981ce81af1b248cd879921d645e401e801909923d4c0fd40a38e260822044c66d0e8e1b0411a865c810705441fc82ef224901d60e2807505de2fca03ac1c503c207dc5ee405580aa38a40fb82b880ab38fc02a82ef057101563d88e3c80631d64044401787920c82007c11f03de040c01880a300ca01541e282db064200640f2800f002e0e04260824902b60bc41cc839b01ae01d41c28083113e04f402782208107040c3cc86a5040e060409f81d2802f019402a83c505b60c8400c81e504da08dc0bc815f0106172c1ae8161050204e43ff8277028a005c17340a3878a0b6c19081e5058a130400782a48063015408183c505b60c8400c81e5001e00c413d82a505421cfc2618249101a0af440086a5028a02cc09e4031820607941e282db0642003c00c8055078201943cc878f01a6080c04e80150146092406b84c303a60e741cf8031032d015608f810300aa068206bc3c505b6) (ReplayFast.packedGroup 6 0xb0c3a885cd007603ec011852d0a9a00fc7978149033e05fc0688199009602ec954842b064a023c03d802b060645c2011c09b0046025201fc7510b9a14b42a6814900a2034201dc75100e201dc2968148805f00b42798010800700b4008804f000603ec016801109e600bc0f88103058606740cf808501b6017c01d803f00c60292042c5cf09e6034490d854d26621334289842d0319000e017802d00720044081850500d6000c034921a80d70044016804f8a0a013a017c02d020600442a580db0b9e13cc16885790d7200ba01fcb5f218e0444886402f805a173c008830101de13cc01f855501ee00ba025c02d00220dac01682ab021e136401681f100d6021402580a7013a09bc01f404b89b201ac0428039022a040c0ce81a321ce436c025803f19d606dc361816f0fc2036a025c51d0a3e44040259104813b068c889851d0a3e44ec0259140810b00b40f8801102060b0c02780a5017501ae01684d900220b0c04e806b09b200440278103005a07c4052809f010902968e480510a99027e0168115022e09d43b987692106205c5af406b813e00e40168ff5002201ac13a80b4813f004401684d90586027604e8677063a39243c585750752033204ec01102060b0c567805f80120c7433b8e4909c204ec35e8f59257e017c1098f9e810b06b467f4081816a055467f406b805a07c467f8119173101163618c1480230044022802d0072040c027840d1829013e877802c8023013c0228011010200b4081808500d6027485a8139215218ac33c86510ca6431c29d80db0b9a3ff2035c011008a0214035809d82220504884406b809e19cc0168011008a021404e86c7216a04e485482b700d5027601680450689021608b8115027a41fa027c045009e020a03ad0810226442a027c045002200e408182c3009e01d48ce8c14809f043c0839109027e442a022c4f90059004601684f90022040c01681f10072018c77682c301b24724028804f008a01043e180850d86096a042c02d020600440f880630b9e01148e480510082179c3638fec80c70aac0164045808a2362008c02d03e2040c0318045013e0c5c008407580ea454409e914880eb041409f914680c700b404081f100720214087810b020613e41558063215209bc55d80e7056e00fc03a8cc680c701440314085805a027408b84f900aa044c8a2808522a1027601684f9211603540829089211a021602882b7204502060fb802d810a07bc081802d010203d404e4081810205740168019010a003c1c080e281030214007818503f900b601682c702ba0b0c04281ef002e07f40d080c70a4e1ffc0408014805b0b0c042803903de005c016814f001e087c07c82231d1e1ffc405811d05ee0564040c375058602043d68211013900b601680a5013a02dc00a408d811a0812052c085005a0b0c00b809d014a031a046c28b044500b6086815d020601f4042800f05860e0400481ef02c2084406e8391075a0e4c0fe80fd030e06840b3825f02b202043ff808d028a390410d80b3041e114c07582cd09a600b421784a70261059e1618527002a02043ff4161821a07f400c808503de0e040ae800f01c713041c981a103f2169c193878f020601f416180bd0a4e0bf400a88010936038c12b87311de60c4a071c5cb11ca20343d580e31081057601c80d2823b1cfc0ac410d810a003c0c2410184c2155414940dd84460b1c1768173018d02ae04e80a58f5a005201ac03504c901ee03d80a5015633e437f8cfe815743cc165811c814b335c16590f3195d0216081803904b101fe081806d81da07ea031c5cf0e5e02ac8a5403f99f20b24664403983ce079401c8318806300c40bc403983ce00e201dc1c719de1cf469b403983ca21cc06e40338066050c06a90988067427402a91f6804f009c84e814123f5009e09e814321350016013908f000a469a013c037004e469c23991ab0c8200cc01c91a30ef200ea01cc181006e009c8d38473006601b40f040278072469c013864b0c9e46cc8ca88c12305009e8d3803f10ea4a248d28033006e009c28e8192807300cc01b91a7007200ee01f803b10e900fe0198169006d00e601c91a7033a073c0ae80a480774a240c740338066469a01cc03708ea11c48d591a7234a06a48d1820122b200e401b8475235606a48d1877908e246948d38641040245640cd9177031e01b40b640398a7a066c8bb4037a34e04fc8d58139234a08f409e8038806714f40ea402783464562002c141006600140d291a2800b00148d88033004e45dc29e8773031e224437581d6800b00dc8d28033004e45dc29e8101007e01fc0028fbd0c6a1ba401d831b0a5611bc329877b234607d4146872b03ce023c2f781eb079a46540428f2f0696043488f403382ce009e0b0819900c6456401980270fbe4a240b381ff2362147c0ba877303d9059e03191590066009c3ec86eb02cd07fe01f807f010607ac0f6c19f234507ae3ef92890eee063c29c832e82c300dc8d2846f09e605820ebc0630332059e8bb853d02cd0266034809882c3040429e9177007e46ac0eb91a30ef20d448ca816111620d6c15a819922b1075e080853d0303067c8bb410180c604048d187770301040601f8037234a018c0f0846f0efe040428b81d683c346ac7da8641031e05b67b0816c82030c2408091b10eda06060c0818e83af)) (q (ReplayFast.packedGroup 6 0x430a01bc03f006d018e01c814a80bb3fb4016405b80b6018a023ccf3008e339a02acae300971ec457240478f6233c2008c19d20be15dc016400580aa0044415819f0009004602a80470062004402586530cf1012e00f804a80230124049801f0cde05240a3819f033a062423c80110097012c2a24011803e150c146832504720044954405583320012023c18b0009004600881b924ad002e005819d0009002e00580470062007c0138ff8808f007c23f86c71fda0052005c00b0036007402086d5008e1f1c33b8033000601541fd8ad480ab015406a81432141011e02e80410daa006c0238001000600ca030c72909ca003202ec04900360074065400b833e03840d4847f0352020c0cf862701e2002a027c7b5009e395c76a84111c4d001604c800480b343bc002405184ea0012014c0290009013618a8004809701a40024049810e0012005c00b0009011e2a68004807b45e4002403b8602001201cc2b7000900c602e8004805f0dac002402d85a20012015c1570009009e0778004804b0aac0024023826a001200fc5cd000900760fa8004803707dc002401983ce001200bc4f9000900562f38004802316ac002400f84e600160078005023d003e00281d90511001600b81e500220014007801f0036031a008c0050155003e0dd8038800b003c3e38004801f0014010801701d2034c012800f07da1b0c23283930981003e00c812d000a008406980150b9606842d3800f03f200ac0fe4005802e0794004810303a6004400286b101a600742be8014800b00c400b80e9001e019415886e10d06004400c80090206074c00b800f00ca03a401681ef000a06840d980d3003a169c193829f02de163c86a880d1002235c293879d060e097a008c017001e0194074810307d608441bb802d03de00441c880d3004a009c0ce8129004600bc0614031804a034a00fc0190f321e3c00b800f00ca03a408181a1065203d40d985a704da08dc102815f054a0c9c8f585cb05ca1ffc3eb802b071a202c018824100b2210200dc06f002d003e0078017802e01fc00d8088802f022c081801703a201b200bc03b002e006400481030f62018403881df003d00ee00b801900ca01ea00bc01b00fd000600084f9002d00de09182291cd5005e000801703ee0aac2e8804b0bcd005e0fa8000801b01cc0354001831600040d4800d0076024400b81a3025e049c0c88097049a02c41cd8048802f00ec2e883a105e6025c24680f3232604cc267400d83e60fac00b8001035217440c5807d001a0ab43a489dd079e09ac1d180a2801b00040d1800d005a00f403e81ef0342005c0d480370e520b048f8916902a21ddc1474037802e00f403e85d100f200040d1800d005a07bc00781a9008e094c06c80c321ee43641818305006e3d9c87f403d80a2071401dc02104b1005e010803d001a01b40e2803d001a008400b806c80031f1c000818b05090006010818b000206ac09681a100ee003403381fb00fa071401d802d001e0b04190804d011a02f487f4077807a07cc084400186ea03fc000405b828604f406a90a680a70654029805a80e7050c06a90b080cf003400080e900fa005c39440438086072459987b516ad010e5a9804300122d52021cb5703921ec4599402589f2009401cc12d0341009627d84f909de00e401280430f321e3c006800f00ca00b40d884d903760f0406180d9089a051401180df01ce1ffc12980310d86223c1208067064e03d40bb82e50549019e44783930641010e00c8017018d009627c8024807313bc27d84f9001a065c012c1d109f6096200dc1e50036028400d8109007200940ef800d0b66076c0ac81b5037e05c40218254807307a407f801b83ca00e401281e3003600249094039804a078c03e8523006a03240d0800d005a0de4004816b10de077403380c3007208cc111826905da046c175406790de00940f18379036a1754277838908a6236a01cc1dd005a060c1f985a7028a1ffc41c80390f6205ec10c806706f900e60a2880110be201441985a703ba08c4056815b02b20ff417d837c804b009401c406f81d2005a012c10303ca000603e800d01da0684000801900de009414982b305ca0cac74a406f80f60062012c00100321e6403e800d01da072a000c25900ee0004080821c8003096403e800d005a03b4064807300ee01bc00081dd03420ff442f880113a202a40be8e41037a0094202820e80f708c43d8823e80ef0024144407390de0962038c2b30f620a8202ad20b00aa4292035c06b2439018e03190a90282485a035c0552189018e02a81392169017e27b8caa80a307d40b1404f84e22f32025c04f00961d240c583ce809f16a42da828280970394010812b0b5a020201fc153019500ee0e280168073078c006402f874a0d5c06081a7061212f2015c63f23d5008e081800f070201f487b81e503de002479980c701a6080c0fc81a10b4e051400a87ff07d2202c113873f1082090402c81fc8023002427a86770022439410a86e307520a8c066401189ea19dc1c090e50dca0ea40e08385019d000e0088103058600e4016800300d600bc0118acf002600ac33b831d0aea0b444758fba8057173c3a885e900e602bc0a684cb0cae1aec09288eb033a11e2011c02b004600b40178011058606a402f402b8046209c0084023805e01ac001802d0022) (q (ReplayFast.packedGroup 5 0x3a3c05c8d12800b1ffc400880b10be011c1fe832280030014005867709ea00540d48041004a003c01c80090032005c003810309621b6c7ad86310966004c00082d50ec900560058005004a00e433b84f50bb90006005837f06f200140d4800909ea0004396816504a100465ce87b1171d00360058009025a2e6c0128017000e002c004800d017e3462006c025000a002c33b8009002e001c27a801b003a0054736800d101a200413b8e0b039a0dfc2ee400d8022005c00388b3003e210406f800c802b007401280110016002400b800707b6346430587ff101622cc2f6801519a100760058009025a2e6a008c01900160024619400b80160074002801b002e0044010400d800a006c028800d1b95008600b80050036014401785551ced007e002801b00a23a32008c7ad0aaa00bc73c400b803a006400d8017000e04b463c8e8b17ce0fa40088e890782169c00f8527196e070c6b38e6b0166002a00fc01b003231e400b80070ffe202c45985ed002a372200ec00500a200743da8154803b005c00f80211bf200741ed80230ffe202c00a85ec80473ba40028017000e04b460e84f506220514293804d01660ed46ce4021800a005c003812d003e3ba460e801d0b9213d418f88b51b3a20344008311028a013435284b4803f1eec69c401d8032017a00bc0010036007406d4007803a00440038ae2802b037c006c6c30055001e025802500362cfc002801b0242000401a8aa90086004427a85c7002e19dc00c803b002a2b0459a83e90a16001c1bc8e490f161bd4398800d11ca20341f7838b108100361e081af0b46007a003c50b15820fa42e383c1035e168c006800721aa203428f801f9002235c15381c309221e7200bc7ad167500460288005802e0012006c00d02de019a006cb21165a1ec45974005800a006400e8059008a0172002c0050105002e3528022800b016c01280628003007c013812d00ca001401684330416052c0058029000217a406b400b805a0014032820b1ff200f4014801d0016111406281c50101002e03280050052082c7fc803d20e6052c02b801d002e006c01b8074800b005c002801100810016032801d002e0124005812d004200b4014801b000a1ca40008011007e018400680530f36013a016c017006100a6004801d0052072402a8ad48053004400b8083005a0194000801b0006005c0088579005200e400f814b00661b3c00b84cc80bf017c3d887bb1951019600f802709ea004423c80690cea13d40188019003a10ec02c806500b901a600888fc80cf2b0456587b1159901963618012807f01940a0803e80cb00fc00b8143244500fe00b90b9027a) (ReplayFast.packedGroup 1 0x1b002e001c0968019001600240068039004a00541ae837906fe00043618137000600441e08005196e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33297 : (runProg 6 (evenMask 217) (s33297,get4 s33297 0) p33297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h44 h64 h76 h80 h84 h99 h103 h108 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,Z6474,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4443,(R Z7657 u99 99),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1640 80),(R Z5164 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2513 113),Z5599,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z148,Z3677,Z6723,Z148⟩,⟨Z1144,Z4702,Z1144,Z1144⟩,⟨(R Z1870 u108 108),Z5274,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2731,(R Z5742 u127 127),Z2731,Z2731⟩⟩,⟨⟨Z347,Z3990,Z6982,Z347⟩,⟨Z1316,Z4819,Z1316,Z1316⟩,⟨(R u120 Z2070 120),(R (R Z5371 u20 20) u84 84),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2964,Z5986,Z2964,Z2964⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4258 u20 20) u84 84),Z7314,(R u76 Z543 76)⟩,⟨(R u76 Z1458 76),Z5067,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2319 109),Z5479,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3093,Z6184,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3496,Z6540,(R u65 Z27 65)⟩,⟨(R Z933 u84 84),Z4528,(R Z7770 u99 99),(R Z933 u84 84)⟩,⟨Z1734,(R (R Z5193 u20 20) u84 84),Z1734,Z1734⟩,⟨(R u49 Z2530 49),(R Z5646 u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z194,Z3756,Z6829,Z194⟩,⟨Z1172,Z4753,Z1172,Z1172⟩,⟨Z1948,Z5304,Z1948,Z1948⟩,⟨(R u120 Z2774 120),(R Z5778 u127 127),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u80 Z381 80),Z4028,Z7084,(R u80 Z381 80)⟩,⟨Z1355,Z4838,Z1355,Z1355⟩,⟨Z2156,(R (R Z5400 u20 20) u84 84),Z2156,Z2156⟩,⟨Z2990,Z6022,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4302 u20 20) u84 84),Z7496,(R u76 Z599 76)⟩,⟨(R u93 Z1493 93),Z5091,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z5510,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3206 u128 128),Z6246,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R Z6588 u99 99),(R u1 Z44 1)⟩,⟨Z1042,Z4556,Z1042,Z1042⟩,⟨(R Z1788 u39 39),Z5219,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),Z5674,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z263,Z3823,Z6857,Z263⟩,⟨Z1200,Z4773,Z1200,Z1200⟩,⟨Z1975,(R (R Z5328 u20 20) u84 84),Z1975,Z1975⟩,⟨(R u120 Z2820 120),(R Z5815 u127 127),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4134,Z7125,(R u1 Z408 1)⟩,⟨Z1386,Z4859,Z1386,Z1386⟩,⟨Z2209,Z5426,Z2209,Z2209⟩,⟨Z3028,Z6069,Z3028,Z3028⟩⟩,⟨⟨(R Z694 u16 16),Z4336,Z7523,(R Z694 u16 16)⟩,⟨(R u29 Z1510 29),Z5112,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),Z5533,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R Z3286 u56 56) 64),Z6362,(R u64 (R Z3286 u56 56) 64),(R u64 (R Z3286 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z6660,(R u1 Z91 1)⟩,⟨Z1116,Z4616,Z1116,Z1116⟩,⟨(R u44 Z1832 44),Z5242,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2649 u56 56),Z5714,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z302,Z3880,Z6911,Z302⟩,⟨(R Z1248 u84 84),(R (R Z4796 u20 20) u84 84),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2048,(R (R Z5349 u20 20) u84 84),Z2048,Z2048⟩,⟨(R (R u120 Z2890 120) u128 128),(R Z5862 u127 127),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4190 u20 20) u84 84),Z7207,(R u76 Z488 76)⟩,⟨Z1417,(R Z4888 u127 127),Z1417,Z1417⟩,⟨(R u44 Z2259 44),Z5457,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6115,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4374,(R Z7597 u99 99),(R u80 Z806 80)⟩,⟨(R u29 Z1565 29),Z5141,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5567,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3357,Z6426,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3458,Z6486,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4466 u127 127),(R Z7688 u99 99),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5176,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z5605,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3691,Z6738,(R Z164 u20 20)⟩,⟨Z1148,(R Z4707 u127 127),Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z5282,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,Z5750,Z2754,Z2754⟩⟩,⟨⟨Z357,Z3998,(R Z7001 u99 99),Z357⟩,⟨Z1328,Z4824,Z1328,Z1328⟩,⟨(R u120 Z2076 120),(R (R Z5376 u20 20) u84 84),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2973,(R Z5994 u99 99),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4270 u20 20) u84 84),Z7341,(R u76 Z547 76)⟩,⟨(R u29 Z1473 29),(R Z5072 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z5492,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3102 u108 108),Z6196,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,Z6552,(R u65 Z31 65)⟩,⟨Z954,Z4535,(R Z7785 u99 99),Z954⟩,⟨Z1750,(R (R Z5198 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u113 Z2550 113),Z5653,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3793,Z6840,(R u65 Z226 65)⟩,⟨Z1180,Z4757,Z1180,Z1180⟩,⟨Z1957,(R Z5311 u127 127),Z1957,Z1957⟩,⟨Z2778,(R Z5788 u127 127),Z2778,Z2778⟩⟩,⟨⟨Z385,Z4038,Z7089,Z385⟩,⟨Z1360,Z4844,Z1360,Z1360⟩,⟨Z2180,(R (R Z5405 u20 20) u84 84),Z2180,Z2180⟩,⟨Z2995,Z6036,Z2995,Z2995⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R (R Z4310 u20 20) u84 84) u127 127),Z7504,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1497 93),Z5096,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z5515,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3216 64),(R Z6260 u99 99),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R Z6596 u99 99),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z4568,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,Z5224,Z1819,Z1819⟩,⟨(R u49 Z2588 49),Z5693,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z281,Z3843,Z6876,Z281⟩,⟨Z1209,Z4781,Z1209,Z1209⟩,⟨(R u103 Z2013 103),(R (R Z5333 u20 20) u84 84),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2869 120),(R Z5842 u127 127),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4143,(R Z7139 u99 99),(R u65 Z446 65)⟩,⟨Z1400,Z4865,Z1400,Z1400⟩,⟨(R Z2238 u108 108),Z5432,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3035,Z6079,Z3035,Z3035⟩⟩,⟨⟨(R u80 Z711 80),Z4351,(R Z7535 u99 99),(R u80 Z711 80)⟩,⟨(R u93 Z1530 93),Z5118,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),Z5539,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3320,Z6372,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,Z6674,(R u1 Z101 1)⟩,⟨Z1120,Z4652,Z1120,Z1120⟩,⟨(R u44 Z1836 44),Z5252,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2653 u20 20) u56 56),Z5720,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z314,Z3885,Z6946,Z314⟩,⟨(R u29 Z1261 29),Z4800,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5353 u20 20) u84 84),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u113 Z2921 113),(R Z5872 u127 127),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z501 76),Z4215,Z7235,(R u76 Z501 76)⟩,⟨(R Z1436 u12 12),(R Z4893 u127 127),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5462,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u44 Z3062 44),Z6130,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 Z811 80),Z4402,(R Z7603 u99 99),(R u80 Z811 80)⟩,⟨(R u29 Z1569 29),Z5146,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),Z5572,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3384,Z6434,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,Z6504,(R u65 Z19 65)⟩,⟨(R Z904 u20 20),Z4502,(R Z7701 u99 99),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5181,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,(R Z5616 u127 127),Z2522,Z2522⟩⟩,⟨⟨(R u76 Z172 76),Z3725,Z6796,(R u76 Z172 76)⟩,⟨Z1158,Z4724,Z1158,Z1158⟩,⟨Z1934,Z5293,Z1934,Z1934⟩,⟨(R u120 Z2763 120),Z5755,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z365,Z4007,Z7039,Z365⟩,⟨Z1335,Z4828,Z1335,Z1335⟩,⟨(R u109 Z2116 109),(R (R (R Z5381 u20 20) u84 84) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2979,Z6006,Z2979,Z2979⟩⟩,⟨⟨Z554,(R (R Z4278 u20 20) u84 84),(R Z7368 u99 99),Z554⟩,⟨(R u93 Z1485 93),(R (R Z5078 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z5497,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6210,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,Z6564,(R u1 Z36 1)⟩,⟨Z962,Z4546,Z7835,Z962⟩,⟨Z1756,(R (R Z5205 u20 20) u84 84),Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z5658,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z3799,Z6845,Z244⟩,⟨Z1186,Z4762,Z1186,Z1186⟩,⟨Z1966,(R (R Z5316 u20 20) u84 84),Z1966,Z1966⟩,⟨Z2787,(R Z5801 u127 127),Z2787,Z2787⟩⟩,⟨⟨Z391,Z4043,Z7095,Z391⟩,⟨Z1368,Z4849,Z1368,Z1368⟩,⟨(R Z2185 u108 108),(R (R Z5410 u20 20) u84 84),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2999,Z6054,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4316,Z7509,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5101 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),(R Z5520 u127 127),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3268 64),Z6272,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z6612,(R u65 Z68 65)⟩,⟨Z1091,(R Z4588 u127 127),Z1091,Z1091⟩,⟨(R u44 Z1823 44),Z5230,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2602 113),(R Z5701 u127 127),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z290,Z3861,Z6891,Z290⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z4785 u20 20) u84 84),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u103 (R Z2026 u99 99) 103),(R (R Z5338 u20 20) u84 84),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u120 Z2876 120),Z5850,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z465,Z4151,Z7146,Z465⟩,⟨Z1406,Z4871,Z1406,Z1406⟩,⟨(R u44 Z2243 44),Z5443,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3048 u127 127),Z6086,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z724,Z4360,Z7542,Z724⟩,⟨(R u93 Z1535 93),Z5127,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5545,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3327,Z6390,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,Z6682,(R u65 Z115 65)⟩,⟨Z1132,Z4667,Z1132,Z1132⟩,⟨Z1857,Z5258,Z1857,Z1857⟩,⟨Z2662,Z5732,Z2662,Z2662⟩⟩,⟨⟨Z329,(R (R Z3911 u20 20) u84 84),Z6951,Z329⟩,⟨(R u93 Z1287 93),Z4806,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2060 103),(R (R Z5361 u20 20) u84 84),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u113 Z2939 113),Z5958,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z533 u12 12),Z4243,Z7269,(R Z533 u12 12)⟩,⟨(R u76 Z1442 76),Z4901,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2310 45),Z5467,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3067,Z6138,Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4414,Z7640,(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1590 93),Z5152,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z5578,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3395,Z6454,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z6524,(R u65 Z23 65)⟩,⟨Z927,Z4518,(R Z7735 u99 99),Z927⟩,⟨Z1723,(R Z5186 u127 127),Z1723,Z1723⟩,⟨(R u49 Z2526 49),(R Z5637 u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z180,Z3733,Z6819,Z180⟩,⟨Z1165,(R Z4730 u127 127),Z1165,Z1165⟩,⟨Z1943,Z5298,Z1943,Z1943⟩,⟨Z2770,Z5772,Z2770,Z2770⟩⟩,⟨⟨(R Z374 u16 16),Z4016,Z7056,(R Z374 u16 16)⟩,⟨Z1348,Z4833,Z1348,Z1348⟩,⟨(R u44 Z2140 44),(R (R Z5388 u20 20) u84 84),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2986,Z6014,Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4289 u20 20) u84 84),Z7491,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1489 93),(R (R Z5085 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R Z5502 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,Z6224,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,(R Z6580 u99 99),(R u1 Z40 1)⟩,⟨(R Z984 u84 84),(R Z4551 u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1762,Z5211,Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z5666,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z255,Z3813,(R Z6851 u99 99),Z255⟩,⟨Z1196,(R Z4767 u127 127),Z1196,Z1196⟩,⟨Z1971,(R (R Z5321 u20 20) u84 84),Z1971,Z1971⟩,⟨(R (R Z2810 u39 39) u56 56),Z5808,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u80 Z396 80),Z4123,Z7110,(R u80 Z396 80)⟩,⟨Z1380,Z4854,Z1380,Z1380⟩,⟨Z2189,(R (R (R Z5417 u20 20) u84 84) u127 127),Z2189,Z2189⟩,⟨Z3012,Z6062,Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4327,Z7514,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z5106,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z5527,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3276 64),Z6286,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨Z87,Z3596,Z6624,Z87⟩,⟨Z1107,Z4604,Z1107,Z1107⟩,⟨(R u44 Z1827 44),Z5236,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2614 113),Z5708,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z297,Z3875,Z6905,Z297⟩,⟨(R u120 Z1237 120),(R (R Z4790 u20 20) u84 84),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2030,(R (R Z5342 u20 20) u84 84),Z2030,Z2030⟩,⟨(R u120 Z2885 120),Z5855,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z482 u12 12),Z4179,Z7203,(R Z482 u12 12)⟩,⟨Z1410,Z4883,Z1410,Z1410⟩,⟨(R u44 Z2248 44),Z5452,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3052,Z6102,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z755 80),(R Z4366 u127 127),(R Z7569 u99 99),(R u80 Z755 80)⟩,⟨(R u29 Z1555 29),Z5136,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u44 Z2440 44),Z5552,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3351,(R Z6414 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,Z6713,(R u65 Z126 65)⟩,⟨Z1137,(R Z4691 u127 127),Z1137,Z1137⟩,⟨(R (R Z1866 u99 99) u108 108),Z5265,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R Z2678 u84 84),(R Z5737 u127 127),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z3985 u20 20) u84 84),Z6972,(R u103 Z341 103)⟩,⟨Z1307,Z4811,Z1307,Z1307⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R Z5366 u20 20) u84 84),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2953,Z5974,Z2953,Z2953⟩⟩,⟨⟨Z538,(R Z4252 u127 127),Z7309,Z538⟩,⟨(R u76 Z1449 76),Z5058,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2315 109),Z5474,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3072 44),Z6154,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 Z823 80),(R Z4419 u127 127),Z7646,(R u80 Z823 80)⟩,⟨Z1606,Z5159,Z1606,Z1606⟩,⟨(R u113 Z2509 113),(R Z5585 u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3424,Z6462,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3454,Z6476,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4447,(R Z7658 u99 99),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1646 80),Z5172,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2514 113),Z5601,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z154,Z3679,Z6728,Z154⟩,⟨Z1145,Z4703,Z1145,Z1145⟩,⟨Z1871,Z5275,Z1871,Z1871⟩,⟨Z2734,Z5744,Z2734,Z2734⟩⟩,⟨⟨Z353,Z3991,Z6984,Z353⟩,⟨Z1321,Z4820,Z1321,Z1321⟩,⟨(R u120 Z2072 120),(R (R (R Z5372 u20 20) u84 84) u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2965,Z5988,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4260 u20 20) u84 84),Z7315,(R u76 Z544 76)⟩,⟨(R Z1461 u84 84),Z5068,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2320 109),(R Z5480 u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6186,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,Z6546,(R u65 Z28 65)⟩,⟨Z934,Z4531,(R Z7771 u99 99),Z934⟩,⟨Z1735,(R (R Z5194 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z5650,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R Z6830 u99 99),(R u1 Z195 1)⟩,⟨Z1175,Z4754,Z1175,Z1175⟩,⟨Z1949,Z5305,Z1949,Z1949⟩,⟨(R u120 Z2775 120),Z5780,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z382,Z4030,Z7085,Z382⟩,⟨Z1356,Z4839,Z1356,Z1356⟩,⟨Z2161,(R (R Z5401 u20 20) u84 84),Z2161,Z2161⟩,⟨Z2991,Z6024,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4304 u20 20) u84 84),Z7501,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1494 93),Z5092,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),Z5511,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3207 u128 128),Z6252,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R Z6590 u99 99),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),Z4563,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,Z5220,Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z5675,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,Z3824,Z6858,Z267⟩,⟨Z1201,Z4774,Z1201,Z1201⟩,⟨Z1976,(R (R Z5329 u20 20) u84 84),Z1976,Z1976⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z5816 u127 127),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4135,(R Z7128 u99 99),(R u1 Z420 1)⟩,⟨Z1394,Z4861,Z1394,Z1394⟩,⟨Z2231,Z5428,Z2231,Z2231⟩,⟨Z3029,Z6070,Z3029,Z3029⟩⟩,⟨⟨(R Z695 u16 16),Z4342,(R Z7531 u99 99),(R Z695 u16 16)⟩,⟨(R u93 Z1527 93),Z5113,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),Z5535,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3317,(R Z6366 u99 99),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,Z6662,(R u1 Z92 1)⟩,⟨Z1117,(R Z4619 u127 127),Z1117,Z1117⟩,⟨(R u44 Z1833 44),Z5244,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2650 u20 20) u56 56),Z5715,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z303,Z3881,Z6914,Z303⟩,⟨Z1254,(R (R Z4797 u20 20) u84 84),Z1254,Z1254⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z5350 u20 20) u84 84),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R (R u120 Z2891 120) u128 128),Z5866,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u76 Z489 76),Z4194,Z7209,(R u76 Z489 76)⟩,⟨Z1420,Z4889,Z1420,Z1420⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5458,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u64 Z3059 64),Z6118,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4378,(R Z7599 u99 99),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1566 29),Z5142,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2470 80),Z5569,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3359,Z6428,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3460,Z6494,(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4467 u127 127),Z7689,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5177 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z5606,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3694,Z6740,(R (R Z165 u12 12) u20 20)⟩,⟨Z1151,(R Z4708 u127 127),Z1151,Z1151⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5283,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2756 u56 56),(R Z5751 u127 127),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z359,Z3999,Z7010,Z359⟩,⟨Z1329,(R Z4825 u127 127),Z1329,Z1329⟩,⟨(R u45 Z2084 45),(R (R Z5377 u20 20) u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2975,(R Z5996 u99 99),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4273 u20 20) u84 84),(R Z7362 u99 99),(R u76 Z548 76)⟩,⟨(R u29 Z1477 29),(R (R Z5073 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R Z5493 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6198 u99 99),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,Z6554,(R u65 Z32 65)⟩,⟨(R Z957 u20 20),Z4536,(R Z7789 u99 99),(R Z957 u20 20)⟩,⟨Z1753,(R (R Z5201 u20 20) u84 84),Z1753,Z1753⟩,⟨(R u113 Z2551 113),Z5654,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3794,Z6842,(R u65 Z227 65)⟩,⟨Z1181,Z4758,Z1181,Z1181⟩,⟨Z1961,(R Z5312 u127 127),Z1961,Z1961⟩,⟨Z2779,Z5796,Z2779,Z2779⟩⟩,⟨⟨Z386,Z4039,Z7091,Z386⟩,⟨Z1362,Z4846,Z1362,Z1362⟩,⟨Z2182,(R (R Z5406 u20 20) u84 84),Z2182,Z2182⟩,⟨Z2996,Z6038,Z2996,Z2996⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z4311 u20 20) u84 84) u127 127),Z7506,(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1499 93),Z5097,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z5516,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,Z6262,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z6606,(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z4572,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1820 44),Z5225,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2589 49),(R Z5697 u127 127),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,Z3854,Z6884,Z285⟩,⟨Z1215,Z4782,Z1215,Z1215⟩,⟨(R u103 Z2019 103),(R (R Z5334 u20 20) u84 84),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 Z2870 120),Z5844,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4146,(R Z7140 u99 99),(R u65 Z447 65)⟩,⟨Z1401,(R Z4867 u127 127),Z1401,Z1401⟩,⟨(R (R Z2239 u99 99) u108 108),Z5434,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3041,Z6080,Z3041,Z3041⟩⟩,⟨⟨(R u80 Z713 80),Z4352,(R Z7537 u99 99),(R u80 Z713 80)⟩,⟨(R u93 Z1531 93),Z5122,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2398 45),Z5540,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3323,Z6378,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,Z6676,(R u1 Z102 1)⟩,⟨Z1121,Z4655,Z1121,Z1121⟩,⟨Z1837,Z5253,Z1837,Z1837⟩,⟨(R (R Z2654 u20 20) u56 56),Z5722,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z317,Z3886,Z6947,Z317⟩,⟨(R u29 Z1267 29),Z4802,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2057 103),(R (R Z5356 u20 20) u84 84),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2927 113),Z5939,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z510,Z4216,(R Z7257 u99 99),Z510⟩,⟨(R (R Z1437 u12 12) u20 20),Z4895,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2299 45),(R Z5463 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3063 64),Z6132,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u80 Z812 80),Z4403,Z7625,(R u80 Z812 80)⟩,⟨(R u93 Z1580 93),(R Z5147 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),Z5574,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3385,Z6440,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z6512,(R u65 Z20 65)⟩,⟨(R Z906 u20 20),Z4506,(R Z7703 u99 99),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5182 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z5620,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z174,Z3726,(R Z6797 u99 99),Z174⟩,⟨Z1160,(R Z4726 u127 127),Z1160,Z1160⟩,⟨Z1936,Z5295,Z1936,Z1936⟩,⟨(R u120 Z2764 120),Z5756,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z366,Z4009,Z7042,Z366⟩,⟨Z1342,Z4829,Z1342,Z1342⟩,⟨(R u109 Z2121 109),(R (R Z5383 u20 20) u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2983,Z6008,Z2983,Z2983⟩⟩,⟨⟨Z556,(R (R Z4280 u20 20) u84 84),Z7390,Z556⟩,⟨(R u93 Z1486 93),(R (R Z5079 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R Z5498 u127 127),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6212,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,(R Z6570 u99 99),(R u1 Z37 1)⟩,⟨Z979,Z4547,Z7840,Z979⟩,⟨Z1759,(R (R Z5206 u20 20) u84 84),Z1759,Z1759⟩,⟨(R u113 Z2555 113),Z5660,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z3800,Z6846,Z247⟩,⟨Z1191,Z4763,Z1191,Z1191⟩,⟨Z1967,(R (R Z5317 u20 20) u84 84),Z1967,Z1967⟩,⟨Z2802,Z5802,Z2802,Z2802⟩⟩,⟨⟨Z392,Z4044,(R Z7098 u99 99),Z392⟩,⟨Z1369,Z4850,Z1369,Z1369⟩,⟨(R Z2186 u108 108),(R (R (R Z5411 u20 20) u84 84) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3005,Z6055,Z3005,Z3005⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4318,Z7510,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z5102,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2361 109),Z5521,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3270 64),Z6274,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z6614,(R u65 Z69 65)⟩,⟨Z1095,Z4595,Z1095,Z1095⟩,⟨Z1824,Z5232,Z1824,Z1824⟩,⟨(R u113 Z2603 113),Z5705,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z294,Z3866,Z6893,Z294⟩,⟨Z1229,(R (R Z4787 u20 20) u84 84),Z1229,Z1229⟩,⟨(R u103 Z2027 103),(R (R (R Z5339 u20 20) u84 84) u127 127),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2878 120),(R Z5851 u127 127),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z466,Z4163,Z7165,Z466⟩,⟨Z1407,Z4873,Z1407,Z1407⟩,⟨(R u44 Z2244 44),Z5448,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3049,Z6090,Z3049,Z3049⟩⟩,⟨⟨(R Z745 u16 16),Z4362,Z7543,(R Z745 u16 16)⟩,⟨(R u93 Z1536 93),Z5129,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),Z5548,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3328,Z6402,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,Z6684,(R u65 Z116 65)⟩,⟨Z1133,(R Z4671 u127 127),Z1133,Z1133⟩,⟨Z1860,Z5261,Z1860,Z1860⟩,⟨(R u120 Z2665 120),Z5733,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u103 Z330 103),Z3978,Z6953,(R u103 Z330 103)⟩,⟨(R u93 Z1292 93),Z4807,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2061 103),(R (R (R Z5362 u20 20) u84 84) u127 127),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2942,Z5962,Z2942,Z2942⟩⟩,⟨⟨(R Z534 u12 12),Z4247,Z7285,(R Z534 u12 12)⟩,⟨Z1443,(R Z4902 u127 127),Z1443,Z1443⟩,⟨(R u45 Z2312 45),Z5468,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u44 Z3068 44),Z6146,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4415,Z7641,(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1591 93),Z5155,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z5579,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3413,Z6456,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R Z6534 u99 99),(R u65 Z24 65)⟩,⟨(R Z930 u84 84),Z4519,(R Z7739 u99 99),(R Z930 u84 84)⟩,⟨Z1729,Z5190,Z1729,Z1729⟩,⟨(R u49 Z2527 49),(R Z5642 u127 127),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3735,(R Z6820 u99 99),(R u76 Z182 76)⟩,⟨Z1167,(R Z4731 u127 127),Z1167,Z1167⟩,⟨Z1945,Z5300,Z1945,Z1945⟩,⟨(R u120 Z2771 120),(R Z5773 u127 127),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4022,(R Z7059 u99 99),(R Z377 u16 16)⟩,⟨Z1349,Z4835,Z1349,Z1349⟩,⟨(R u44 Z2150 44),(R (R (R Z5389 u20 20) u84 84) u127 127),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2987,Z6016,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4292 u20 20) u84 84),(R Z7492 u99 99),(R u76 Z593 76)⟩,⟨(R u93 Z1490 93),(R (R Z5086 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z5506,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3169 64),Z6228,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3540,(R Z6582 u99 99),(R u1 Z41 1)⟩,⟨(R Z985 u84 84),(R Z4552 u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1763,Z5213,Z1763,Z1763⟩,⟨Z2575,Z5667,Z2575,Z2575⟩⟩,⟨⟨Z258,Z3816,(R Z6852 u99 99),Z258⟩,⟨Z1197,(R (R Z4768 u20 20) u84 84),Z1197,Z1197⟩,⟨Z1972,(R (R Z5322 u20 20) u84 84),Z1972,Z1972⟩,⟨(R u120 (R u103 Z2816 103) 120),Z5809,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4126 u20 20) u84 84),Z7118,(R u80 Z397 80)⟩,⟨Z1381,Z4856,Z1381,Z1381⟩,⟨(R u44 Z2197 44),Z5418,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3015,Z6064,Z3015,Z3015⟩⟩,⟨⟨Z671,Z4330,Z7516,Z671⟩,⟨(R u29 Z1507 29),Z5108,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z5530,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3277 64),Z6350,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z6654,Z88⟩,⟨Z1108,Z4611,Z1108,Z1108⟩,⟨Z1828,Z5237,Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z5710,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z298,Z3877,Z6906,Z298⟩,⟨(R u120 Z1242 120),(R (R Z4792 u20 20) u84 84),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2041,(R (R Z5343 u20 20) u84 84),Z2041,Z2041⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z5856 u127 127),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z483 u12 12),Z4183,Z7204,(R Z483 u12 12)⟩,⟨Z1411,Z4884,Z1411,Z1411⟩,⟨(R u44 Z2253 44),(R Z5453 u127 127),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3054,Z6106,Z3054,Z3054⟩⟩,⟨⟨(R u80 Z759 80),(R Z4367 u127 127),Z7576,(R u80 Z759 80)⟩,⟨(R u29 Z1556 29),(R Z5137 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z5554,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨Z3352,(R Z6416 u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,Z6719,(R u65 Z128 65)⟩,⟨Z1140,Z4698,Z1140,Z1140⟩,⟨(R Z1867 u99 99),Z5266,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u49 Z2682 49),Z5738,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z3986 u20 20) u84 84),Z6974,(R u103 Z342 103)⟩,⟨Z1309,(R Z4812 u127 127),Z1309,Z1309⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z5367 u20 20) u84 84),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨Z2958,Z5978,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4254 u20 20) u84 84),Z7310,(R u76 Z539 76)⟩,⟨(R u76 Z1451 76),Z5060,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2316 109),Z5475,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3080,Z6156,Z3080,Z3080⟩⟩,⟨⟨(R u80 Z827 80),Z4426,(R Z7652 u99 99),(R u80 Z827 80)⟩,⟨(R u64 Z1624 64),Z5160,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2510 113),(R Z5586 u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3427,Z6464,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,Z6478,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4451,Z7661,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1649 80),Z5173,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2515 113),Z5602,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3689,Z6729,(R (R Z162 u12 12) u20 20)⟩,⟨Z1146,Z4704,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5276 u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2742,Z5745,Z2742,Z2742⟩⟩,⟨⟨Z354,Z3992,Z6989,Z354⟩,⟨Z1323,Z4821,Z1323,Z1323⟩,⟨(R u120 Z2073 120),(R (R Z5373 u20 20) u84 84),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2970,Z5990,Z2970,Z2970⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4262 u20 20) u84 84),(R Z7323 u99 99),(R u76 Z545 76)⟩,⟨(R u29 Z1469 29),Z5070,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),Z5488,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3100 u128 128),Z6192,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,Z6548,(R u65 Z29 65)⟩,⟨Z936,Z4532,(R Z7772 u99 99),Z936⟩,⟨Z1736,(R (R Z5196 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R Z5651 u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3765,Z6831,(R u1 Z201 1)⟩,⟨Z1177,Z4755,Z1177,Z1177⟩,⟨Z1950,(R Z5306 u127 127),Z1950,Z1950⟩,⟨(R u120 Z2776 120),Z5786,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z383,Z4031,(R Z7086 u99 99),Z383⟩,⟨Z1357,Z4842,Z1357,Z1357⟩,⟨Z2170,(R (R (R Z5402 u20 20) u84 84) u127 127),Z2170,Z2170⟩,⟨Z2993,Z6030,Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4306 u20 20) u84 84),Z7502,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1495 93),Z5093,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z5512,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3208 u128 128),Z6256,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R Z6592 u99 99),(R u65 Z62 65)⟩,⟨(R u29 Z1057 29),Z4565,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1791 u39 39),(R Z5221 u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2586 49),(R Z5679 u127 127),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z270,Z3825,Z6860,Z270⟩,⟨Z1203,Z4777,Z1203,Z1203⟩,⟨(R u103 Z2007 103),(R (R Z5330 u20 20) u84 84),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2832 103),Z5840,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4138,Z7129,(R u65 Z434 65)⟩,⟨Z1395,Z4862,Z1395,Z1395⟩,⟨(R (R Z2236 u99 99) u108 108),Z5429,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3033,Z6072,Z3033,Z3033⟩⟩,⟨⟨Z696,Z4343,(R Z7533 u99 99),Z696⟩,⟨(R u93 Z1528 93),(R Z5114 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z5536,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3318,(R Z6368 u99 99),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,Z6664,(R u1 Z99 1)⟩,⟨Z1118,(R Z4620 u127 127),Z1118,Z1118⟩,⟨Z1834,Z5245,Z1834,Z1834⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z5716 u127 127),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z306,Z3882,Z6918,Z306⟩,⟨(R u29 Z1255 29),(R (R (R Z4798 u20 20) u84 84) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2052 u39 39),(R (R (R Z5351 u20 20) u84 84) u127 127),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z5867 u127 127),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u76 Z499 76),Z4210,(R Z7218 u99 99),(R u76 Z499 76)⟩,⟨Z1426,Z4891,Z1426,Z1426⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5459,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u44 Z3060 44),Z6122,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4384,(R Z7601 u99 99),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1567 29),Z5143,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2476 80),Z5570,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3375,Z6430,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3462,Z6496,(R u1 Z11 1)⟩,⟨Z883,Z4494,(R Z7697 u99 99),Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5178,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R Z5607 u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3707,Z6742,(R (R Z166 u12 12) u20 20)⟩,⟨Z1154,Z4722,Z1154,Z1154⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5284 u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2757 u56 56),(R Z5752 u127 127),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z360,Z4002,Z7014,Z360⟩,⟨Z1330,Z4826,Z1330,Z1330⟩,⟨(R u109 Z2110 109),(R (R Z5379 u20 20) u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2976,Z5998,Z2976,Z2976⟩⟩,⟨⟨Z550,(R (R Z4274 u20 20) u84 84),(R Z7364 u99 99),Z550⟩,⟨(R u29 Z1483 29),(R (R Z5074 u20 20) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),Z5494,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z6200 u99 99),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,Z6558,(R u65 Z34 65)⟩,⟨(R Z959 u20 20),Z4543,(R Z7792 u99 99),(R Z959 u20 20)⟩,⟨Z1754,(R (R Z5202 u20 20) u84 84),Z1754,Z1754⟩,⟨(R u113 Z2552 113),Z5656,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3795,Z6843,(R u65 Z232 65)⟩,⟨Z1182,Z4759,Z1182,Z1182⟩,⟨Z1962,(R (R Z5313 u20 20) u84 84),Z1962,Z1962⟩,⟨Z2780,Z5797,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z388 80),Z4040,Z7092,(R u80 Z388 80)⟩,⟨Z1363,Z4847,Z1363,Z1363⟩,⟨(R Z2183 u108 108),(R (R (R Z5407 u20 20) u84 84) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2997,Z6046,Z2997,Z2997⟩⟩,⟨⟨Z618,(R (R (R Z4312 u20 20) u84 84) u127 127),Z7507,Z618⟩,⟨Z1500,Z5099,Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z5518,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3265 64),Z6264,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3582,Z6608,(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z4584,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z5228,Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z5699,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z286,Z3855,Z6887,Z286⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z4783 u127 127),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R Z5335 u20 20) u84 84),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u120 Z2872 120),Z5845,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z455,Z4147,(R Z7141 u99 99),Z455⟩,⟨Z1403,Z4869,Z1403,Z1403⟩,⟨(R (R Z2240 u99 99) u108 108),Z5438,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R Z3046 u127 127),Z6082,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z714,Z4358,Z7540,Z714⟩,⟨(R u93 Z1533 93),Z5125,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),(R Z5541 u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3324,Z6382,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,Z6678,(R u1 Z103 1)⟩,⟨Z1122,Z4656,Z1122,Z1122⟩,⟨(R u44 Z1838 44),Z5256,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 Z2659 120),Z5723,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z321,Z3889,Z6948,Z321⟩,⟨(R u93 Z1281 93),Z4803,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2058 103),(R (R Z5358 u20 20) u84 84),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u113 Z2933 113),Z5954,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z4227,(R Z7261 u99 99),Z512⟩,⟨(R (R Z1438 u12 12) u20 20),Z4896,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2300 45),Z5464,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u44 Z3064 44) 64),(R Z6134 u99 99),(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4404,(R Z7634 u99 99),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1581 93),Z5148,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2493 49),Z5575,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3392,Z6442,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,Z6514,(R u65 Z21 65)⟩,⟨(R Z907 u20 20),Z4515,Z7725,(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5184,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R Z5624 u127 127),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3729,Z6798,(R u76 Z176 76)⟩,⟨Z1161,(R Z4727 u127 127),Z1161,Z1161⟩,⟨Z1937,Z5296,Z1937,Z1937⟩,⟨Z2768,(R Z5760 u127 127),Z2768,Z2768⟩⟩,⟨⟨Z369,Z4010,(R Z7044 u99 99),Z369⟩,⟨Z1344,Z4831,Z1344,Z1344⟩,⟨(R u109 Z2122 109),(R (R Z5385 u20 20) u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2984,Z6010,Z2984,Z2984⟩⟩,⟨⟨Z557,(R (R Z4285 u20 20) u84 84),Z7489,Z557⟩,⟨(R u93 Z1487 93),(R (R Z5081 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z5500,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6214,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3533,(R Z6572 u99 99),(R u1 Z38 1)⟩,⟨Z980,Z4548,Z7844,Z980⟩,⟨Z1760,(R (R (R Z5207 u20 20) u84 84) u127 127),Z1760,Z1760⟩,⟨(R u113 Z2556 113),Z5661,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z249,Z3810,(R Z6848 u99 99),Z249⟩,⟨Z1193,Z4765,Z1193,Z1193⟩,⟨Z1968,(R (R Z5318 u20 20) u84 84),Z1968,Z1968⟩,⟨Z2805,Z5805,Z2805,Z2805⟩⟩,⟨⟨(R u80 Z394 80),(R Z4046 u127 127),Z7107,(R u80 Z394 80)⟩,⟨Z1370,Z4852,Z1370,Z1370⟩,⟨Z2187,(R (R Z5415 u20 20) u84 84),Z2187,Z2187⟩,⟨Z3006,Z6058,Z3006,Z3006⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4322,Z7512,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1504 29),Z5104,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2362 109),Z5522,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3271 64),Z6278,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3594,Z6616,(R u65 Z70 65)⟩,⟨Z1096,Z4599,Z1096,Z1096⟩,⟨Z1825,Z5233,Z1825,Z1825⟩,⟨(R u113 Z2605 113),(R Z5706 u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z295,Z3868,Z6895,Z295⟩,⟨(R u120 Z1231 120),(R (R Z4788 u20 20) u84 84),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u103 (R Z2028 u99 99) 103),(R (R Z5340 u20 20) u84 84),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u120 Z2879 120),(R Z5852 u127 127),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z478,Z4167,Z7174,Z478⟩,⟨Z1408,Z4874,Z1408,Z1408⟩,⟨(R u44 Z2245 44),Z5449,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3050 u127 127),Z6092,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z747 u16 16),Z4363,Z7544,(R Z747 u16 16)⟩,⟨Z1553,Z5132,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5549,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3335,Z6410,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,Z6694,(R u65 Z117 65)⟩,⟨Z1134,Z4675,Z1134,Z1134⟩,⟨Z1863,Z5262,Z1863,Z1863⟩,⟨(R u120 Z2666 120),Z5735,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u103 Z333 103),Z3979,Z6960,(R u103 Z333 103)⟩,⟨(R u93 Z1293 93),Z4808,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z5363 u20 20) u84 84),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨Z2946,Z5964,Z2946,Z2946⟩⟩,⟨⟨(R Z536 u12 12),Z4248,Z7307,(R Z536 u12 12)⟩,⟨(R u76 Z1445 76),(R Z4903 u127 127),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2313 109),Z5471,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6148,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4416,(R Z7643 u99 99),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1593 93),(R Z5156 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),(R Z5580 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3417,(R Z6458 u99 99),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R Z6536 u99 99),(R u65 Z25 65)⟩,⟨(R Z931 u84 84),Z4526,Z7745,(R Z931 u84 84)⟩,⟨Z1730,(R Z5191 u127 127),Z1730,Z1730⟩,⟨(R u49 Z2528 49),Z5644,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3738,Z6821,(R u76 Z185 76)⟩,⟨Z1169,(R Z4732 u127 127),Z1169,Z1169⟩,⟨Z1946,Z5301,Z1946,Z1946⟩,⟨(R u120 Z2772 120),Z5774,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4023,Z7082,(R Z379 u16 16)⟩,⟨Z1353,Z4836,Z1353,Z1353⟩,⟨(R u44 Z2151 44),(R (R Z5397 u20 20) u84 84),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2988,Z6018,Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4294 u20 20) u84 84),Z7493,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1491 93),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R Z5507 u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3183,Z6238,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3542,(R Z6584 u99 99),(R u1 Z42 1)⟩,⟨(R Z986 u84 84),Z4553,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1786 u39 39),Z5216,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2576 49),Z5670,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z261,Z3818,(R Z6853 u99 99),Z261⟩,⟨Z1198,Z4770,Z1198,Z1198⟩,⟨Z1973,(R (R Z5324 u20 20) u84 84),Z1973,Z1973⟩,⟨(R u120 Z2817 120),(R Z5810 u127 127),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z398,Z4130,(R Z7119 u99 99),Z398⟩,⟨Z1382,Z4857,Z1382,Z1382⟩,⟨(R u44 Z2198 44),Z5420,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3018,(R Z6066 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R Z692 u16 16),Z4332,Z7517,(R Z692 u16 16)⟩,⟨(R u29 Z1508 29),Z5109,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2381,(R Z5531 u127 127),Z2381,Z2381⟩,⟨(R u64 Z3280 64),Z6354,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,Z6656,(R u1 Z89 1)⟩,⟨Z1111,Z4612,Z1111,Z1111⟩,⟨(R u44 Z1829 44),Z5238,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2626 u99 99),Z5711,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z299,Z3878,Z6907,Z299⟩,⟨(R u120 Z1243 120),(R (R Z4793 u20 20) u84 84),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2043,(R (R Z5345 u20 20) u84 84),Z2043,Z2043⟩,⟨(R (R u120 Z2888 120) u128 128),Z5860,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z485 u12 12),Z4184,Z7205,(R Z485 u12 12)⟩,⟨Z1413,Z4886,Z1413,Z1413⟩,⟨(R u44 Z2254 44),Z5454,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u44 Z3055 44),Z6113,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z776,(R Z4368 u127 127),(R Z7579 u99 99),Z776⟩,⟨(R u29 Z1557 29),Z5138,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u44 Z2446 44),(R Z5558 u127 127),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3353,Z6418,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3672,Z6720,(R Z139 u99 99)⟩,⟨Z1142,Z4699,Z1142,Z1142⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5267 u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u113 Z2708 113),Z5740,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z3987 u20 20) u84 84),Z6977,(R u103 Z344 103)⟩,⟨Z1310,Z4815,Z1310,Z1310⟩,⟨Z2067,(R (R Z5368 u20 20) u84 84),Z2067,Z2067⟩,⟨Z2959,Z5982,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4255 u20 20) u84 84),(R Z7311 u99 99),(R u76 Z541 76)⟩,⟨Z1452,Z5062,Z1452,Z1452⟩,⟨(R u109 Z2317 109),Z5476,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3082,Z6172,Z3082,Z3082⟩⟩,⟨⟨Z830,Z4427,(R Z7654 u99 99),Z830⟩,⟨(R Z1627 u16 16),Z5162,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2511 113),Z5593,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3430,Z6470,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3456,Z6482,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4462,Z7680,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1654 u128 128),Z5175,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2516 113),Z5603,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3690,Z6736,(R Z163 u12 12)⟩,⟨Z1147,(R Z4706 u127 127),Z1147,Z1147⟩,⟨(R u109 Z1905 109),Z5280,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2753,(R Z5746 u127 127),Z2753,Z2753⟩⟩,⟨⟨Z356,Z3994,Z6993,Z356⟩,⟨Z1327,Z4823,Z1327,Z1327⟩,⟨(R u120 Z2075 120),(R (R Z5375 u20 20) u84 84),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2972,Z5992,Z2972,Z2972⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4266 u20 20) u84 84),(R Z7334 u99 99),(R u76 Z546 76)⟩,⟨(R u29 Z1470 29),Z5071,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),Z5489,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6194,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,Z6550,(R u65 Z30 65)⟩,⟨Z953,Z4534,(R Z7783 u99 99),Z953⟩,⟨Z1749,(R (R Z5197 u20 20) u84 84),Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R Z5652 u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R Z6839 u99 99),(R u65 Z221 65)⟩,⟨Z1179,Z4756,Z1179,Z1179⟩,⟨Z1951,Z5310,Z1951,Z1951⟩,⟨Z2777,(R Z5787 u127 127),Z2777,Z2777⟩⟩,⟨⟨(R u80 Z384 80),Z4037,Z7087,(R u80 Z384 80)⟩,⟨Z1359,Z4843,Z1359,Z1359⟩,⟨Z2179,(R (R Z5403 u20 20) u84 84),Z2179,Z2179⟩,⟨Z2994,Z6034,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4308 u20 20) u84 84),(R Z7503 u99 99),(R u76 Z605 76)⟩,⟨(R u93 Z1496 93),Z5095,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),Z5514,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3209,(R Z6258 u99 99),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R Z6594 u99 99),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z4567,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,Z5222,Z1818,Z1818⟩,⟨(R u49 Z2587 49),(R Z5692 u127 127),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z277,Z3830,Z6861,Z277⟩,⟨Z1204,Z4778,Z1204,Z1204⟩,⟨(R u103 Z2012 103),(R (R Z5331 u20 20) u84 84),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2867 120),Z5841,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4142,(R Z7137 u99 99),(R u65 Z441 65)⟩,⟨Z1396,Z4863,Z1396,Z1396⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5430 u127 127),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3034,Z6078,Z3034,Z3034⟩⟩,⟨⟨(R u80 Z708 80),Z4350,(R Z7534 u99 99),(R u80 Z708 80)⟩,⟨(R u93 Z1529 93),Z5116,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),Z5537,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3319,Z6370,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z6666,(R u1 Z100 1)⟩,⟨Z1119,Z4651,Z1119,Z1119⟩,⟨(R u44 Z1835 44),(R Z5246 u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2652 u20 20),Z5719,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z308,Z3883,Z6921,Z308⟩,⟨(R u29 Z1260 29),Z4799,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5352 u20 20) u84 84),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u49 Z2895 49),(R Z5868 u127 127),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z500 76),Z4211,(R Z7229 u99 99),(R u76 Z500 76)⟩,⟨(R (R Z1434 u12 12) u20 20),Z4892,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5461,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3061,Z6126,Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4394,(R Z7602 u99 99),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1568 29),Z5145,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5571 u127 127),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3382,Z6432,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R Z6500 u99 99),(R u1 Z18 1)⟩,⟨Z900,Z4495,(R Z7699 u99 99),Z900⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5180,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z5608,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3710,Z6794,(R (R Z167 u12 12) u20 20)⟩,⟨Z1155,Z4723,Z1155,Z1155⟩,⟨Z1924,Z5292,Z1924,Z1924⟩,⟨(R u120 Z2762 120),Z5754,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z363,Z4006,Z7029,Z363⟩,⟨Z1332,Z4827,Z1332,Z1332⟩,⟨(R u109 Z2115 109),(R (R Z5380 u20 20) u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2978,Z6000,Z2978,Z2978⟩⟩,⟨⟨Z551,(R (R Z4276 u20 20) u84 84),(R Z7366 u99 99),Z551⟩,⟨(R u93 Z1484 93),(R (R Z5077 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z5496,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6204,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z35,Z3527,Z6560,Z35⟩,⟨(R Z960 u20 20),Z4544,Z7810,(R Z960 u20 20)⟩,⟨Z1755,(R (R Z5203 u20 20) u84 84),Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z5657,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3797,Z6844,(R u65 Z233 65)⟩,⟨Z1184,Z4761,Z1184,Z1184⟩,⟨Z1963,(R (R Z5314 u20 20) u84 84),Z1963,Z1963⟩,⟨Z2785,Z5799,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z390 80),Z4042,Z7093,(R u80 Z390 80)⟩,⟨Z1366,(R Z4848 u127 127),Z1366,Z1366⟩,⟨(R Z2184 u108 108),(R (R Z5409 u20 20) u84 84),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2998,Z6050,Z2998,Z2998⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4314,Z7508,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z5100,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z5519,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3267 64),Z6270,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3585,Z6610,(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R Z4587 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,Z5229,Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z5700,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z289,Z3856,Z6889,Z289⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z4784 u20 20) u84 84),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R (R Z5337 u20 20) u84 84),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u120 Z2873 120),(R Z5846 u127 127),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z459,Z4150,(R Z7143 u99 99),Z459⟩,⟨Z1404,Z4870,Z1404,Z1404⟩,⟨(R Z2241 u99 99),(R Z5442 u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3047 u127 127),Z6084,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z722,Z4359,Z7541,Z722⟩,⟨(R u93 Z1534 93),(R Z5126 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5544,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3325,Z6386,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,Z6680,(R u1 Z104 1)⟩,⟨Z1131,Z4664,Z1131,Z1131⟩,⟨Z1856,(R Z5257 u127 127),Z1856,Z1856⟩,⟨(R u120 Z2660 120),(R Z5724 u127 127),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z323 u39 39),Z3892,(R Z6950 u99 99),(R Z323 u39 39)⟩,⟨(R u93 Z1286 93),Z4804,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R (R Z5360 u20 20) u84 84),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u113 Z2934 113),Z5956,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,Z4235,(R Z7263 u99 99),Z531⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z4897 u127 127),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2304 45),Z5466,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u44 Z3066 44),(R Z6136 u99 99),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4410,Z7635,(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1582 93),Z5150,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2498 49),(R Z5576 u127 127),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3393,Z6450,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z6516,(R u65 Z22 65)⟩,⟨Z926,Z4516,(R Z7733 u99 99),Z926⟩,⟨Z1712,Z5185,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z5633,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3732,Z6818,(R u76 Z178 76)⟩,⟨Z1164,(R Z4728 u127 127),Z1164,Z1164⟩,⟨Z1940,(R Z5297 u127 127),Z1940,Z1940⟩,⟨Z2769,Z5768,Z2769,Z2769⟩⟩,⟨⟨Z372,Z4012,Z7054,Z372⟩,⟨Z1347,Z4832,Z1347,Z1347⟩,⟨Z2136,(R (R Z5387 u20 20) u84 84),Z2136,Z2136⟩,⟨Z2985,Z6012,Z2985,Z2985⟩⟩,⟨⟨Z564,(R (R Z4288 u20 20) u84 84),Z7490,Z564⟩,⟨(R u93 Z1488 93),(R (R Z5083 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z5501,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6216,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3534,(R Z6578 u99 99),(R u1 Z39 1)⟩,⟨(R Z983 u84 84),(R Z4550 u127 127),Z7846,(R Z983 u84 84)⟩,⟨Z1761,Z5209,Z1761,Z1761⟩,⟨(R u113 Z2557 113),(R Z5662 u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z250,Z3811,(R Z6850 u99 99),Z250⟩,⟨Z1195,Z4766,Z1195,Z1195⟩,⟨Z1969,(R (R Z5320 u20 20) u84 84),Z1969,Z1969⟩,⟨(R Z2809 u56 56),(R Z5806 u127 127),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z395,(R Z4047 u127 127),(R Z7109 u99 99),Z395⟩,⟨Z1374,Z4853,Z1374,Z1374⟩,⟨(R Z2188 u108 108),(R (R (R Z5416 u20 20) u84 84) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3009,Z6060,Z3009,Z3009⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4326,(R Z7513 u99 99),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5105,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z5526,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3274 64),Z6284,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,Z6620,(R u65 Z71 65)⟩,⟨Z1099,Z4603,Z1099,Z1099⟩,⟨(R u44 Z1826 44),(R Z5234 u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2612 113),(R Z5707 u127 127),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z296,Z3874,Z6903,Z296⟩,⟨(R u120 Z1236 120),(R (R Z4789 u20 20) u84 84),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5341 u20 20) u84 84),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u120 Z2882 120),Z5854,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z481 u12 12),Z4171,Z7202,(R Z481 u12 12)⟩,⟨Z1409,(R Z4875 u127 127),Z1409,Z1409⟩,⟨(R u44 Z2247 44),Z5451,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3051 u127 127),Z6094,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z748 u16 16),Z4364,Z7559,(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),Z5133,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,(R Z5550 u127 127),Z2435,Z2435⟩,⟨Z3337,Z6412,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,Z6704,(R u65 Z125 65)⟩,⟨Z1135,Z4676,Z1135,Z1135⟩,⟨(R (R Z1865 u99 99) u108 108),Z5263,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u120 Z2671 120),Z5736,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u103 Z336 103),Z3983,Z6971,(R u103 Z336 103)⟩,⟨Z1304,Z4810,Z1304,Z1304⟩,⟨(R u103 Z2063 103),(R (R Z5364 u20 20) u84 84),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2952,Z5966,Z2952,Z2952⟩⟩,⟨⟨(R Z537 u12 12),(R Z4251 u127 127),Z7308,(R Z537 u12 12)⟩,⟨Z1446,(R (R Z5057 u20 20) u84 84),Z1446,Z1446⟩,⟨(R u109 Z2314 109),(R Z5472 u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6150,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4418 u127 127),Z7644,(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1604 u127 127),Z5158,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2508 113),Z5584,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3422,(R Z6460 u99 99),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,Z6538,(R u65 Z26 65)⟩,⟨(R Z932 u84 84),Z4527,Z7761,(R Z932 u84 84)⟩,⟨Z1733,(R Z5192 u127 127),Z1733,Z1733⟩,⟨(R u49 Z2529 49),Z5645,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3741,Z6823,(R Z190 u84 84)⟩,⟨Z1170,Z4751,Z1170,Z1170⟩,⟨Z1947,(R Z5302 u127 127),Z1947,Z1947⟩,⟨(R u120 Z2773 120),Z5777,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z380,Z4025,Z7083,Z380⟩,⟨Z1354,(R Z4837 u127 127),Z1354,Z1354⟩,⟨(R u44 Z2152 44),(R (R Z5398 u20 20) u84 84),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2989,Z6020,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4296 u20 20) u84 84),Z7495,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1492 93),Z5088,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),(R Z5508 u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3205 u128 128),Z6242,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R Z6586 u99 99),(R u1 Z43 1)⟩,⟨Z988,Z4555,Z988,Z988⟩,⟨(R Z1787 u39 39),Z5217,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2577 49),(R Z5671 u127 127),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z262,Z3821,(R Z6854 u99 99),Z262⟩,⟨Z1199,Z4771,Z1199,Z1199⟩,⟨Z1974,(R (R (R Z5326 u20 20) u84 84) u127 127),Z1974,Z1974⟩,⟨(R u120 (R u103 Z2819 103) 120),Z5814,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u80 Z399 80),Z4132,Z7122,(R u80 Z399 80)⟩,⟨Z1383,(R Z4858 u127 127),Z1383,Z1383⟩,⟨(R u44 Z2199 44),Z5425,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3023,(R Z6068 u99 99),Z3023,Z3023⟩⟩,⟨⟨(R Z693 u16 16),Z4334,(R Z7522 u99 99),(R Z693 u16 16)⟩,⟨(R u29 Z1509 29),Z5110,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z5532,Z2382,Z2382⟩,⟨(R u64 Z3283 64),Z6356,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,Z6658,(R u1 Z90 1)⟩,⟨Z1114,Z4615,Z1114,Z1114⟩,⟨Z1830,Z5240,Z1830,Z1830⟩,⟨Z2628,Z5712,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3879,Z6909,Z300⟩,⟨(R u120 Z1247 120),(R (R Z4794 u20 20) u84 84),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2045,(R (R Z5347 u20 20) u84 84),Z2045,Z2045⟩,⟨(R u120 Z2889 120),(R Z5861 u127 127),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4187 u127 127),(R Z7206 u99 99),(R u76 Z486 76)⟩,⟨Z1414,Z4887,Z1414,Z1414⟩,⟨(R u44 Z2256 44),Z5455,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u64 Z3057 64),Z6114,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4370,(R Z7588 u99 99),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1564 29),Z5139,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z5566,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨Z3355,Z6420,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3675,(R Z6722 u99 99),Z141⟩,⟨Z1143,Z4700,Z1143,Z1143⟩,⟨(R (R Z1869 u99 99) u108 108),Z5271,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u113 Z2714 113),Z5741,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z3988 u20 20) u84 84),Z6979,(R u103 Z346 103)⟩,⟨Z1315,Z4816,Z1315,Z1315⟩,⟨(R u120 Z2068 120),(R (R Z5370 u20 20) u84 84),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2962,Z5984,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4256 u20 20) u84 84),Z7312,(R u76 Z542 76)⟩,⟨(R u76 Z1455 76),Z5064,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2318 109),Z5478,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3087,Z6178,Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4435,(R Z7656 u99 99),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1638 80),Z5163,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2512 113),Z5598,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3451,Z6472,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33297 ok33297)
