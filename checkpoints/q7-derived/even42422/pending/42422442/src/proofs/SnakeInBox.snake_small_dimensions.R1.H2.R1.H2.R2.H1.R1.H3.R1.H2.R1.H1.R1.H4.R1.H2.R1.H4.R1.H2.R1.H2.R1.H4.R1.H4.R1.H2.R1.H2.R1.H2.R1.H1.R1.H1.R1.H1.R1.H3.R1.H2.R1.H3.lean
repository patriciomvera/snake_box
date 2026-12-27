import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s36229 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 81373255860236) (lf 57349)) (node (lf 95119098552453) (lf 14362894422) (lf 95119098552453) (lf 95119098552453)) (node (lf 12684992669) (lf 1144001175227432990) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 139653010145376) (lf 1876131) (lf 1876131))) (node (node (lf 4899020807) (lf 3309933) (lf 17181229094) (lf 4899020807)) (node (lf 1044936279962468488) (lf 783709906368053272) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1646665) (lf 7084360466799689891884) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 10403086356) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161207443) (lf 10940022812) (lf 7969876236634862157862) (lf 14161207443)) (node (lf 7583834157) (lf 8264898035527627112476) (lf 7583834157) (lf 7583834157)) (node (lf 16309182611) (lf 1008901980485746734) (lf 16309182611) (lf 16309182611)) (node (lf 7584194641) (lf 891802896575283236) (lf 7584194641) (lf 7584194641))) (node (node (lf 10330573011789929414664) (lf 1008901984982138926) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339772813353) (lf 1144000075715805212) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608356753915930) (lf 123157516910646) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445881521099734106334) (lf 138005084799056) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1204363) (lf 3162439) (lf 90169483231246) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 17047249022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 9371729708147047514152) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 1130504670667014152) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793297612932) (lf 3277175) (lf 134153572876356) (lf 7379454317793297612932)) (node (lf 3020201997) (lf 9371765728147973521432) (lf 3020201997) (lf 3020201997)) (node (lf 57729259970569) (lf 8855301941074556616748) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 16845553686) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190661) (lf 107212987596830) (lf 8560262135479863541828) (lf 99516071190661)) (node (lf 31339638464533) (lf 8264925057125391384604) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003799) (lf 7084369478396991160372) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880243) (lf 91269867634726) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878684850667668) (lf 13087703092) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288703145) (lf 8855211861385427648542) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820701) (lf 105561438453824) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 1130537662727225452) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 118757188632596) (lf 9463472261)) (node (lf 22542605918217) (lf 6641539518842936737816) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441906360) (lf 864783495753891880) (lf 140750441906360) (lf 140750441906360)) (node (lf 15369543845) (lf 10403020812) (lf 15369543845) (lf 15369543845))) (node (node (lf 10537246853) (lf 3539327) (lf 16509747280) (lf 10537246853)) (node (lf 1433647) (lf 10201235480) (lf 1433647) (lf 1433647)) (node (lf 1044953874296258756) (lf 963864886579478572) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 12348489755) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301523) (lf 774711505823563816) (lf 1153055659521900632) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 100066027552796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068439) (lf 9371846808334429126708) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826975260759) (lf 1130534360702631992) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 121506572181645) (lf 963875879145463872) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564861) (lf 8855247890182446678046) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 13422461000) (lf 1827031) (lf 1827031)) (node (lf 3326231) (lf 108860778528776) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 107763145932836) (lf 4764852231)) (node (lf 7046766601) (lf 7084324427007554584600) (lf 7046766601) (lf 7046766601)) (node (lf 13490495621) (lf 1008898683830009896) (lf 13490495621) (lf 13490495621)) (node (lf 15638257831) (lf 16845488142) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 10939990040) (lf 135256305746036) (lf 783713206178758790)) (node (lf 1071961176664260750) (lf 1143997876692549656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040648847) (lf 810743598760230958) (lf 16040648847) (lf 16040648847)) (node (lf 17114718443) (lf 15838961772) (lf 17114718443) (lf 17114718443))) (node (node (lf 7896026205551489900690) (lf 94568939421740) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107859607) (lf 1080949679992766492) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 1144013269855338548) (lf 53332287332377) (lf 53332287332377)) (node (lf 9372058511608756486326) (lf 138001997496390) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8191210140077751713934) (lf 109964250021960) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 900806792530427934) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 131949717749844) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195173) (lf 1153012773199069192) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3522875) (lf 107761535320076) (lf 286739)) (node (lf 99517413499013) (lf 15033983072) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 7895981175048344272936) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 1144046255204171888) (lf 1892515) (lf 1892515))) (node (node (lf 4899282953) (lf 3260783) (lf 127555697705016) (lf 4899282953)) (node (lf 90068884478223274941366282) (lf 810731501447970840) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 98967589650476) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474212521) (lf 1130504671472320532) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 29139004465171) (lf 1144021518205829148) (lf 1153049059096592422) (lf 29139004465171)) (node (lf 925761) (lf 9371702679952213475356) (lf 925761) (lf 925761)) (node (lf 64327403610181) (lf 1144009971320127534) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363561) (lf 1130531060825522212) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84122774184073) (lf 107214061666350) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772715033) (lf 7379454321087469649950) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810587) (lf 9372026953419035902006) (lf 1810587) (lf 1810587)) (node (lf 141304358904033) (lf 17181925456) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1597587) (lf 3342663) (lf 118756785979406) (lf 1597587)) (node (lf 100616656707719) (lf 5829873772398985314328) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325167) (lf 7084369471799921393704) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 85221278613512) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 3219847) (lf 118760544075846) (lf 2885787659)) (node (lf 95119232770189) (lf 8265006119719660945432) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745161) (lf 8265042159511796252716) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930605) (lf 1130512368188047382) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 810733705035423890) (lf 963877533244899358) (lf 972886377069412422) (lf 810733705035423890)) (node (lf 93089501971846011145191444) (lf 9371729701549977747484) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 100067638165556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415253) (lf 1130531060959739942) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 253979) (lf 900819985864613942) (lf 253979) (lf 253979)) (node (lf 864792845495992488) (lf 6715398556030482104350) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810589) (lf 9371909865326282195008) (lf 1810589) (lf 1810589)) (node (lf 3416479) (lf 140754334679156) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 3539287) (lf 9002983966861419020308) (lf 10000375941)) (node (lf 7046766631) (lf 86871619387416) (lf 7046766631) (lf 7046766631)) (node (lf 680003) (lf 8855337967672552390696) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 747682759690207244) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 774708756306296856) (lf 130856380121176) (lf 1171471)) (node (lf 7449468943) (lf 8855401009271242670104) (lf 7449468943) (lf 7449468943)) (node (lf 1044953874296242312) (lf 9371954890327439704108) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 69826438291503) (lf 13154607172) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 100615985504407) (lf 11275624488) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 864776895999770652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 12080283700) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798700558169410289718) (lf 1130512371275055172) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 990895282651873420) (lf 12885426211) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056381) (lf 819741999237611550) (lf 2056381) (lf 2056381)) (node (lf 1826975) (lf 131954818023496) (lf 1826975) (lf 1826975)) (node (lf 3490073) (lf 134149546344456) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 127554355527716) (lf 9597689991)) (node (lf 128104447402149) (lf 8855211858086892765208) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027664485213765386246) (lf 11275305000) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781959) (lf 882790748645785614) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435940873) (lf 107212585271320) (lf 8560036937906308562980) (lf 5435940873)) (node (lf 4362461229) (lf 6715326497336932417564) (lf 4362461229) (lf 4362461229)) (node (lf 15973531790) (lf 819750795330633774) (lf 15973531790) (lf 15973531790)) (node (lf 140203773452463) (lf 16375513115) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1253401) (lf 11544059948) (lf 1253401) (lf 1253401)) (node (lf 135801968418967) (lf 8265105201110486532124) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509769) (lf 864791192335286326) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056435) (lf 1130531063107223622) (lf 2056435) (lf 2056435))) (node (node (lf 352291) (lf 131948912214083) (lf 352291) (lf 352291)) (node (lf 8389140541) (lf 10603888670) (lf 8389140541) (lf 8389140541)) (node (lf 140752589652184) (lf 139646433460308) (lf 140752589652184) (lf 140752589652184)) (node (lf 3326245) (lf 882780299124572168) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 127552744914956) (lf 1138821)) (node (lf 8412526037914533249156) (lf 131952335093872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341879) (lf 774711503206318120) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 1130484879457419272) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111943) (lf 3482023) (lf 135252279214136) (lf 110512261111943)) (node (lf 11745452171) (lf 98966247473176) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 819749695819005996) (lf 57730333745223) (lf 57730333745223)) (node (lf 1049465172316979368) (lf 1130531059751780372) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 29139004465157) (lf 810734798842003486) (lf 1153049060304551992) (lf 29139004465157)) (node (lf 12282405043) (lf 7084324429206577840156) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 8855446057362144362542) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507124990184) (lf 1130537657895387172) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 119307280507017) (lf 864790088998453300) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953443865) (lf 9371702681051725103134) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056403) (lf 8265042170506912530496) (lf 2056403) (lf 2056403)) (node (lf 141304291786976) (lf 1130534362850115672) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 17181032462) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 7379400274593406222360) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441187619047702584) (lf 8855256902879259574312) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 1130531058946473992) (lf 16443580645) (lf 16443580645))) (node (node (lf 765696608578928779) (lf 3441021) (lf 134153707094086) (lf 765696608578928779)) (node (lf 130304812884133) (lf 9371810764144247308312) (lf 130304812884133) (lf 130304812884133)) (node (lf 110514274869385) (lf 963864884029325356) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177963) (lf 1130533258909286422) (lf 16175177963) (lf 16175177963))) (node (node (lf 1237015) (lf 10940039198) (lf 1062968266563715152) (lf 1237015)) (node (lf 101716973740181) (lf 8264952078723155656732) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 7896071253637961613364) (lf 122610110881991) (lf 122610110881991)) (node (lf 64328208916533) (lf 1130538757541249062) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1269907) (lf 1080963977066709046) (lf 1269907) (lf 1269907)) (node (lf 864792845361676440) (lf 8264925058224903012382) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510338079) (lf 131954281152576) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 78074452492296) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 118757322850326) (lf 13221666949)) (node (lf 3825541157) (lf 7895963151853741735960) (lf 3825541157) (lf 3825541157)) (node (lf 1613893) (lf 92367298920488) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 85221547048972) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603750407) (lf 819738699561877528) (lf 130857453863016) (lf 25840603750407)) (node (lf 131403384971407) (lf 8855446045267516456984) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906414733) (lf 11543740460) (lf 15906414733) (lf 15906414733)) (node (lf 140203907735787) (lf 16845946950) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118209782161559) (lf 878297596391964716) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508503) (lf 105563585773596) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 117659824472116) (lf 1777753) (lf 1777753)) (node (lf 140204310323415) (lf 1130522266879852612) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10551960965571011592206) (lf 105561438314560) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056383) (lf 9371765731446508404766) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 1008923970718318676) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490077) (lf 6789140484234552836104) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134610055) (lf 3309923) (lf 17181212708) (lf 10134610055)) (node (lf 101716168319113) (lf 6641611576436974796824) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430052551) (lf 7084333445201925619756) (lf 14430052551) (lf 14430052551)) (node (lf 62129453998121) (lf 137998239399950) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 663565) (lf 878288799225069596) (lf 7305793448880598712356) (lf 663565)) (node (lf 385065) (lf 7895918118056491204636) (lf 385065) (lf 385065)) (node (lf 6510223433) (lf 9371765740242601426990) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 16846340214) (lf 1974385) (lf 1974385))) (node (node (lf 31337759301641) (lf 107213927448620) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 9371909845535072895004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687688) (lf 12214501430) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852565098911132447113276) (lf 1130538759688732742) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1400995) (lf 1597524) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 8855401012569777553438) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 1080981566635507798) (lf 843843) (lf 843843)) (node (lf 3309863) (lf 972852292208951304) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 135249326424076) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 1015875) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 783718699776720936) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 738675560167014408) (lf 1876069) (lf 1876069))) (node (node (lf 110512261243017) (lf 3309941) (lf 118760409858116) (lf 110512261243017)) (node (lf 1417261) (lf 8264961083723387158552) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 819749698503360556) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 1130538756333289492) (lf 7315742763) (lf 7315742763))) (node (node (lf 99516071190675) (lf 864777994370547742) (lf 972885277557784644) (lf 99516071190675)) (node (lf 16308953267) (lf 6641611578635998052380) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254355) (lf 131953073193006) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986913395) (lf 882796796832153638) (lf 7986913395) (lf 7986913395))) (node (node (lf 119309428007061) (lf 963869287243235380) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107974297) (lf 7379472335485979164702) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321749) (lf 963875879145603136) (lf 6510321749) (lf 6510321749)) (node (lf 1157564758318907584) (lf 1130534363923857512) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 82473304375316) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 702645113075236888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151800) (lf 7896071247040891846696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 1130538755527983112) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049483) (lf 3383707) (lf 15570108496) (lf 95118293049483)) (node (lf 1062944631225090188) (lf 109961363914776) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906181) (lf 1144008871808499756) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057823917) (lf 11007123492) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832447000599) (lf 86869740642334) (lf 140751984590928) (lf 47832447000599)) (node (lf 134702591025317) (lf 9371756723147742019612) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 864790092823658548) (lf 135804250415255) (lf 135804250415255)) (node (lf 134706416615604) (lf 101165472284728) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10478164980977407000588) (lf 100066497888310) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516147) (lf 7084360459103108497438) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 139650862661696) (lf 15101321431) (lf 15101321431)) (node (lf 3424531) (lf 90169080578056) (lf 3424531) (lf 3424531)))) (node (node (node (lf 2617319431) (lf 3539291) (lf 7305658333195195957270) (lf 2617319431)) (node (lf 57728185999397) (lf 756688308603781144) (lf 57728185999397) (lf 57728185999397)) (node (lf 11953940559313576148996) (lf 117659019165736) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 1130534357749841932) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911367) (lf 83568521404440) (lf 134156257230956) (lf 96217938911367)) (node (lf 131404458745999) (lf 1080947481775046680) (lf 131404458745999) (lf 131404458745999)) (node (lf 15839297676) (lf 810743596075876398) (lf 15839297676) (lf 15839297676)) (node (lf 132507192058031) (lf 14496784472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532423) (lf 864785697394393132) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855638) (lf 109961632350236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 1080962874937835572) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050111280365750) (lf 1130534361507938372) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 855771350710796430) (lf 963880284506996808) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1400987) (lf 8855301933377975222302) (lf 1400987) (lf 1400987)) (node (lf 1585320401457315920) (lf 1144031961552699476) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440927) (lf 6789149491433807593480) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3260777) (lf 118758396592166) (lf 13355901063)) (node (lf 828755251310133384) (lf 783709903683698712) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 118210990497927) (lf 8264925065921484406828) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282128667113555558440) (lf 1130533258372415502) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 82814444134824463330082835) (lf 810737553593761820) (lf 1153040262869221412) (lf 82814444134824463330082835)) (node (lf 4362444841) (lf 711654511353249820) (lf 4362444841) (lf 4362444841)) (node (lf 1728595) (lf 8855301942174068244526) (lf 1728595) (lf 1728595)) (node (lf 7584211049) (lf 747687708499165220) (lf 7584211049) (lf 7584211049))) (node (node (lf 48929945329673) (lf 878307492130979886) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 1080949680798302236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866572952) (lf 8855401025763917086774) (lf 123159866572952) (lf 123159866572952)) (node (lf 14093884496544365527102) (lf 138004279394384) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274414894044227608610) (lf 139646433132611) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559213) (lf 131951999451166) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 131956428636256) (lf 1892581) (lf 1892581)) (node (lf 3277107) (lf 140746615816200) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 90169349013516) (lf 286725)) (node (lf 125905692598437) (lf 117660831416406) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 6420241649148895789096) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1144037459111149664) (lf 1925351) (lf 1925351))) (node (node (lf 1677795333) (lf 3342701) (lf 108863999754296) (lf 1677795333)) (node (lf 1044936279962452104) (lf 9371729699350954491928) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535120453701) (lf 810742496564248620) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608430249) (lf 16845537300) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161436819) (lf 10469531676) (lf 891803991053746214) (lf 14161436819)) (node (lf 925741) (lf 8855193845887406506012) (lf 925741) (lf 925741)) (node (lf 1089988771729391762) (lf 1080959575597416494) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7584161873) (lf 1130512369127571492) (lf 7584161873) (lf 7584161873))) (node (node (lf 10330573028832560988180) (lf 11678277678) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772813337) (lf 6346436652957855711262) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 9371954895824997842998) (lf 1827037) (lf 1827037)) (node (lf 9445881521099733975230) (lf 135250333057104) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335435) (lf 3211591) (lf 101164599672846) (lf 1335435)) (node (lf 100617059377319) (lf 139648916504700) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292319) (lf 7379508369780556333096) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 882790748243132424) (lf 7852630117) (lf 7852630117))) (node (node (lf 900812294652502150) (lf 3342711) (lf 135253084520516) (lf 900812294652502150)) (node (lf 7315234853) (lf 7379562404179991855128) (lf 7315234853) (lf 7315234853)) (node (lf 57730333810761) (lf 105564659515436) (lf 57730333810761) (lf 57730333810761)) (node (lf 1126030764565946538) (lf 1130494776001740822) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 99516339626117) (lf 963857187447529502) (lf 8707836088069808390212) (lf 99516339626117)) (node (lf 64325255864357) (lf 8855220867485170778140) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 7379517383576880857140) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 137999850012710) (lf 16309182643) (lf 16309182643))) (node (node (lf 972878684850667656) (lf 864791188308672547) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288703129) (lf 94568603549726) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369885) (lf 1144019866924777536) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 1130537662861443182) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 134150351650836) (lf 10000343173)) (node (lf 57727112241189) (lf 711652309645639704) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 9371810772940340330536) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 16845471756) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11610988677) (lf 1335363) (lf 2097232) (lf 11610988677)) (node (lf 7449468971) (lf 83571205898264) (lf 7449468971) (lf 7449468971)) (node (lf 972888033719779464) (lf 9371909854331165917228) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826572574827) (lf 12349300792) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 100615582834835) (lf 864783498371137576) (lf 1153055660595642472) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 819740902410338332) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 963869282075836468) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162455) (lf 1130537659237564472) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 846763051944411276) (lf 1008911880586788928) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548467) (lf 98966650126366) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 1144024264971288648) (lf 17114587351) (lf 17114587351)) (node (lf 3375385) (lf 9127460872) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617434119) (lf 3473761) (lf 108862657576996) (lf 2617434119)) (node (lf 57728185999369) (lf 774702704428941336) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026930679425286276) (lf 9371954888128416448552) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 738675560569667598) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739465) (lf 10201096216) (lf 17181868148) (lf 1006739465)) (node (lf 1071961176664227982) (lf 6198817663272125448220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845455) (lf 9371756733043346669614) (lf 16040845455) (lf 16040845455)) (node (lf 140203773485231) (lf 16846258284) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7896026202252887867526) (lf 94563637682220) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 10469670940) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972287513) (lf 864791189650931766) (lf 48933972287513) (lf 48933972287513)) (node (lf 1024123) (lf 972886381565771846) (lf 1024123) (lf 1024123))) (node (node (lf 1335331) (lf 1144024269602144328) (lf 1335331) (lf 1335331)) (node (lf 4362575925) (lf 109961766567966) (lf 4362575925) (lf 4362575925)) (node (lf 123709958095064) (lf 1144046255204073556) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227941) (lf 8560117987306438590472) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 108861046964236) (lf 548883)) (node (lf 125906229502117) (lf 16107462768) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523358271) (lf 8264916056523206393896) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 17046683772) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869319544422404) (lf 3285391) (lf 129754720993336) (lf 79791760605869319544422404)) (node (lf 11745468587) (lf 7896017195049270280216) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852103) (lf 810742499248603180) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789159081) (lf 1130511268542185492) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 29139004497941) (lf 774708756708950046) (lf 7969876246530466807864) (lf 29139004497941)) (node (lf 1466419) (lf 6420241642551826022428) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 8265105211006091182126) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419347177) (lf 1130533259848810532) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094462613) (lf 1144021519413788718) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542185) (lf 7895963155152276619294) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827027) (lf 12214829110) (lf 1827027) (lf 1827027)) (node (lf 141304358904001) (lf 1044953871208480856) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 127552879132686) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 6420169582758764707864) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325151) (lf 7379517376979811090472) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 137997836746760) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033517067) (lf 3375485) (lf 127556637229126) (lf 5033517067)) (node (lf 130303739125925) (lf 8855301930079440338968) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135164195684672269221896) (lf 8855337969871575646252) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68726792429613) (lf 85222218137622) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 810731505810817156) (lf 1008895937332641822) (lf 140750776565830) (lf 810731505810817156)) (node (lf 93091568025198314593337364) (lf 6715425576528734748700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 819754096549871668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 64329148440629) (lf 1130533259983028262) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 221203) (lf 900827140072210486) (lf 221203) (lf 221203)) (node (lf 864792845495992472) (lf 7084333437505344225310) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826911) (lf 8855446067257749012544) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 140754334695542) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 101165136543766) (lf 11074117765)) (node (lf 31338833174537) (lf 711652312329994264) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 109962437656616) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1130494775330652172) (lf 7047274567) (lf 7047274567))) (node (node (lf 2080497675) (lf 810737553325326360) (lf 134154915053656) (lf 2080497675)) (node (lf 61026049810471) (lf 117657945423896) (lf 61026049810471) (lf 61026049810471)) (node (lf 1486246156182241290) (lf 131952938975276) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 13503521126143666995246) (lf 16845930564) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118208171548823) (lf 13087604776) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 7896071240443822080028) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 98964368687156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421719) (lf 107762542051396) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8117414155484147122316) (lf 12886237248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564851) (lf 7896026205547059920926) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 13422788680) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 135249057988616) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 129753378816036) (lf 10134560903)) (node (lf 101716168335497) (lf 94568200896536) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027736542807803314182) (lf 139649252048936) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 1130511268139532302) (lf 16577781927) (lf 16577781927))) (node (node (lf 663567) (lf 1144003925751349272) (lf 1153012775078117412) (lf 663567)) (node (lf 385069) (lf 7084261378811794538524) (lf 385069) (lf 385069)) (node (lf 15973728398) (lf 7896026214343152943150) (lf 15973728398) (lf 15973728398)) (node (lf 16040911023) (lf 16375832692) (lf 16040911023) (lf 16040911023))) (node (node (lf 13745439023113) (lf 11543273516) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 8855401011470265925660) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509721) (lf 109963377180726) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056427) (lf 1130533262130511942) (lf 2056427) (lf 2056427))) (node (node (lf 417827) (lf 688163) (lf 417827) (lf 417827)) (node (lf 4094074925) (lf 86869740781598) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 8855446079352376918102) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 7969876220142187741192) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 129751768203276) (lf 1204357)) (node (lf 8412526040113556504708) (lf 131954482577520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 9371720700947792756776) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 1130485978969063432) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325701) (lf 3195253) (lf 17181376568) (lf 92919001325701)) (node (lf 15772016811) (lf 810731504132325400) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 7896026213243641315372) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110232232) (lf 1130533258775068692) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 46732801187861) (lf 878300893987373086) (lf 891820483728162884) (lf 46732801187861)) (node (lf 12148170899) (lf 7895981168451274506268) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 123156980039726) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140753663541484) (lf 1130538757407031332) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 119309428007063) (lf 900818886352986164) (lf 119309428007063) (lf 119309428007063)) (node (lf 11511056563710483300376) (lf 6420241643651337650206) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1728667) (lf 8855337980866691924032) (lf 1728667) (lf 1728667)) (node (lf 141304291786944) (lf 1130537661385048152) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 4630585349) (lf 3293521) (lf 882783597659455502) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 7895909108658213191704) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 141300197744825) (lf 100066832859176) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241477) (lf 1130533257969762312) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3506557) (lf 135253218738246) (lf 1155085)) (node (lf 130303739076749) (lf 900803493995544600) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906183) (lf 1080958476085788716) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057873069) (lf 1130534358420930582) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 17044108140563) (lf 10603749406) (lf 1071975465952673872) (lf 17044108140563)) (node (lf 103916265447589) (lf 8855247889082935050268) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 8265006135112823734324) (lf 122610110881943) (lf 122610110881943)) (node (lf 13724936101522781798452) (lf 140754334040102) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1269899) (lf 12215148598) (lf 1269899) (lf 1269899)) (node (lf 516157) (lf 95668115193886) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 1080969472007602240) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 82472499068936) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 134150485868566) (lf 13221798021)) (node (lf 2751766537) (lf 8264898033328603856920) (lf 2751766537) (lf 2751766537)) (node (lf 55531042054213) (lf 1144006672785244200) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927719) (lf 137998105182220) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 864780748853870616) (lf 134155988795496) (lf 96217938911371)) (node (lf 105015105872015) (lf 123155503644696) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906611341) (lf 139649520484396) (lf 15906611341) (lf 15906611341)) (node (lf 16175194347) (lf 1269840) (lf 16175194347) (lf 16175194347))) (node (node (lf 100615985488019) (lf 810742501865848876) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633258007) (lf 864776898684125212) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348821) (lf 963869284625989684) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323383) (lf 1044942876092203076) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10551960982613777399830) (lf 107215269625920) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 7379562407478526738462) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 1080981565829988436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522845) (lf 7969732104954111623176) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 101166210285606) (lf 11208351879)) (node (lf 128105521160357) (lf 6715398552731947221016) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503794375) (lf 7379481350381815316524) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040712) (lf 1130522263255973902) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 663561) (lf 756694358065217564) (lf 7969876235535350530084) (lf 663561)) (node (lf 532527) (lf 8264852999531353325596) (lf 532527) (lf 532527)) (node (lf 7583965257) (lf 864786791604420654) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 2097179) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 48929945346057) (lf 1144021519279570988) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 8855446047466539712540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905540248) (lf 100063880314934) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089087) (lf 140754334302278) (lf 2089087) (lf 2089087))) (node (node (lf 1466531) (lf 10939760724) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 117658348077086) (lf 8389107757) (lf 8389107757)) (node (lf 876611) (lf 9372026971011221946454) (lf 876611) (lf 876611)) (node (lf 3326247) (lf 1044909887320621064) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 17181016076) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 1597564) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575599) (lf 8264925063722461151272) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 1130493675550572552) (lf 7315726437) (lf 7315726437))) (node (node (lf 756688309476966532) (lf 3211639) (lf 127556503011396) (lf 756688309476966532)) (node (lf 3020251173) (lf 8855256894083166552088) (lf 3020251173) (lf 3020251173)) (node (lf 44535120437257) (lf 864785692092792876) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960523) (lf 140747891441684) (lf 7449960523) (lf 7449960523))) (node (node (lf 99516339626131) (lf 900809546275553310) (lf 1062957271447371844) (lf 99516339626131)) (node (lf 16308920467) (lf 7084333436405832597532) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254343) (lf 11677958190) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 1130511269750145062) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007049) (lf 12080021539) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719529) (lf 774706002963824670) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389402717) (lf 1008911876090396736) (lf 8389402717) (lf 8389402717)) (node (lf 141303352131776) (lf 1130537662458789992) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 101165002326036) (lf 2483200005)) (node (lf 1384489) (lf 9371648634557661675544) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 8265006128515753967656) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 140747891343368) (lf 15906676901) (lf 15906676901))) (node (node (lf 10537246859) (lf 3408255) (lf 15838576720) (lf 10537246859)) (node (lf 1062952877763674252) (lf 963853888913047576) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119310502109321) (lf 8265105209906579554348) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177901) (lf 16845668388) (lf 16175177901) (lf 16175177901))) (node (node (lf 47830836371463) (lf 107212987924510) (lf 140753058463824) (lf 47830836371463)) (node (lf 103915996881045) (lf 7084369465202851627036) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164807) (lf 9371810779537410097204) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443654324) (lf 138001057972280) (lf 16443654324) (lf 16443654324))) (node (node (lf 10478164998020038606868) (lf 107214598537270) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516123) (lf 7379508364282998194206) (lf 516123) (lf 516123)) (node (lf 1843423) (lf 1144019866925105216) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 91268592222216) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 1153040261929697302) (lf 4764803079)) (node (lf 57727112224777) (lf 6420241640352802766872) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 9371909852132142661672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1130537656284774412) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480967) (lf 1080947480969109528) (lf 135255768875116) (lf 10671480967)) (node (lf 855780147877691534) (lf 9372026936926361485336) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15839494284) (lf 7896017207143898185774) (lf 15839494284) (lf 15839494284)) (node (lf 17114734831) (lf 16846094424) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782210711) (lf 878307491996762156) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957927) (lf 900805695703154716) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 9372026952319524274228) (lf 53332287348761) (lf 53332287348761)) (node (lf 1144050111280234678) (lf 1130537660042870852) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 999886538786652302) (lf 13423108168) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056363) (lf 105563719991326) (lf 2056363) (lf 2056363)) (node (lf 1585320401323098192) (lf 1080987063388209236) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490079) (lf 7305658325498614562824) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 127554489745446) (lf 13356032135)) (node (lf 1044936279962468516) (lf 7895990173451506008088) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15503909063) (lf 8855220876281263800364) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960348811304) (lf 1130534357884059662) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10134659219) (lf 89620667334684) (lf 8560118003799113007142) (lf 10134659219)) (node (lf 368681) (lf 9371657643955939688476) (lf 368681) (lf 368681)) (node (lf 5839167571) (lf 105564793733166) (lf 5839167571) (lf 5839167571)) (node (lf 7584211025) (lf 1130494776941264932) (lf 7584211025) (lf 7584211025))) (node (node (lf 48932092846101) (lf 900815593925050414) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653868811560468630) (lf 9372026939125384740892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 117659958689846) (lf 778333) (lf 778333)) (node (lf 115457101795695841518534718) (lf 138004547862608) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274378863047984037892) (lf 1080981571400237142) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559197) (lf 1080950780309930014) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 1080987064193646688) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 8560262102494514708488) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286727) (lf 3391803) (lf 91268860657676) (lf 286727)) (node (lf 99517145063557) (lf 1144031966183538774) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592311) (lf 7084324435803647606824) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 16107143280) (lf 1990887) (lf 1990887))) (node (node (lf 2751668233) (lf 3211631) (lf 12348686392) (lf 2751668233)) (node (lf 1400875) (lf 7084360455804573614104) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 7896017206044386557996) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789388489) (lf 1130493676355878932) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 972868784883367974) (lf 7748434236364146507923)) (node (lf 532521) (lf 92369446043676) (lf 532521) (lf 532521)) (node (lf 64327403610195) (lf 11677630510) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192107241) (lf 1130522264732368932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560988168) (lf 11677491246) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558569) (lf 6420223629252828135454) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810643) (lf 131953610063926) (lf 1810643) (lf 1810643)) (node (lf 9445881521099197104318) (lf 138005219033168) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1597579) (lf 3260743) (lf 108861181181966) (lf 1597579)) (node (lf 96218610196615) (lf 139646433460291) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114325175) (lf 8264952085320225423400) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 1130511267736879112) (lf 7315693637) (lf 7315693637))) (node (node (lf 900812294652502148) (lf 3449251) (lf 17181474884) (lf 900812294652502148)) (node (lf 7315234829) (lf 864774696976515096) (lf 7315234829) (lf 7315234829)) (node (lf 48933703852041) (lf 864785694777147436) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 1130504671606538262) (lf 1941613) (lf 1941613))) (node (node (lf 6641530511650192507012) (lf 963859941058854942) (lf 8781623064364780814404) (lf 6641530511650192507012)) (node (lf 64325255864341) (lf 95667980976156) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151174) (lf 8264961099116549947444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056519836713138) (lf 1130522264866586662) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972878684850651272) (lf 864791194952532022) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101716973658265) (lf 774706005648179230) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843421) (lf 8855401031261475225664) (lf 1843421) (lf 1843421)) (node (lf 3326211) (lf 1130538762373087342) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 135249863294996) (lf 11074084997)) (node (lf 3825541159) (lf 8264852997332330070040) (lf 3825541159) (lf 3825541159)) (node (lf 581699) (lf 7896107275837910876200) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 738675560435449868) (lf 1892455) (lf 1892455))) (node (node (lf 11611119757) (lf 734172511369134104) (lf 127557845188696) (lf 11611119757)) (node (lf 3154436111) (lf 1143997876692221976) (lf 3154436111) (lf 3154436111)) (node (lf 1044945627757707400) (lf 8855446056262632734764) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826572574767) (lf 16845832248) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118207768879251) (lf 92364614426664) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 9371765730346996776988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 1008905279020630068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975162423) (lf 1130538758749208632) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 990878240020267148) (lf 1008913531800387648) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548459) (lf 810734802667208734) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 117661166649416) (lf 14967038111) (lf 14967038111)) (node (lf 3408153) (lf 118756383326216) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 11006509092) (lf 4764917767)) (node (lf 101716168335525) (lf 7895981166252251250712) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 131952670539816) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1130494775464869902) (lf 16040911047) (lf 16040911047))) (node (node (lf 122893) (lf 13087473688) (lf 6789149506826970382372) (lf 122893)) (node (lf 8781505959233624260750) (lf 6346391615862070296604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15973728454) (lf 7084369475098456277038) (lf 15973728454) (lf 15973728454)) (node (lf 16040943791) (lf 15973179502) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026205551489900678) (lf 1080958479508570156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669463) (lf 85770229153820) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287234073) (lf 8265006136212335362102) (lf 53332287234073) (lf 53332287234073)) (node (lf 1040507) (lf 1130522267014070342) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 117653516222531) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 900806795214782494) (lf 4362575917) (lf 4362575917)) (node (lf 140752589668572) (lf 1015892) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260709) (lf 1153022668803866632) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 9395896332) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 16107044931) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309039) (lf 8855211866882985787432) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 1130480481410842632) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325703) (lf 3309935) (lf 130854232637496) (lf 92919001325703)) (node (lf 11611234443) (lf 8264952076524132401176) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 9371756731943835041836) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992019110461640) (lf 1130512368053829652) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46731190542357) (lf 878296495940796446) (lf 972878680488017976) (lf 46731190542357)) (node (lf 3691421747) (lf 6641602571436743295004) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 8855401021365870575662) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731837160) (lf 1071946881670430756) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 119307280507029) (lf 819754099167117364) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953542169) (lf 8264898036627138740254) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 139650191573046) (lf 2056415) (lf 2056415)) (node (lf 141304358772929) (lf 1130531064315183192) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1089541) (lf 3293515) (lf 134149948997646) (lf 1089541)) (node (lf 127005875364007) (lf 6641530511643681980440) (lf 127005875364007) (lf 127005875364007)) (node (lf 9371810785588483047582) (lf 7896026211044618059816) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6778560549) (lf 1130522262853320712) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3391869) (lf 129755660517446) (lf 9597722763)) (node (lf 130303739125901) (lf 105563317338136) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502125765) (lf 109962706092076) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429788193594314408036) (lf 1130522263792844822) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 810733704834072708) (lf 1080953531370700830) (lf 1153040265150922822) (lf 810733704834072708)) (node (lf 93091568025196665124454420) (lf 7084360458003596869660) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 7379562419573154644020) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329300565) (lf 1130534359494672422) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1286299) (lf 100066497560630) (lf 1286299) (lf 1286299)) (node (lf 833265998702641304) (lf 783713202218582046) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510338135) (lf 123158187999296) (lf 6510338135) (lf 6510338135)) (node (lf 3514795) (lf 76974940848136) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3211609) (lf 108861718052886) (lf 13221601413)) (node (lf 57728185999399) (lf 9371657641756916432920) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630403) (lf 1080956277062533160) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1130504670935449612) (lf 7047274535) (lf 7047274535))) (node (node (lf 2080497671) (lf 810731500307120152) (lf 135254426697816) (lf 2080497671)) (node (lf 96218744414351) (lf 963853891463200792) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906611397) (lf 1080958476891324460) (lf 15906611397) (lf 15906611397)) (node (lf 13503584177088541573166) (lf 13288128539) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 100615582834823) (lf 1144006675268616232) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772698647) (lf 8265006121918684200988) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 8265105214304626065460) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421687) (lf 138001863278660) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1302559) (lf 12885450816) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 8264961087021922041886) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 139651399532616) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 17180983304) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 134151425392676) (lf 11208302727)) (node (lf 128105521160359) (lf 774702707113295896) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821732469624815622) (lf 1144006672785571880) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 891797947900542990) (lf 15503777959) (lf 15503777959))) (node (node (lf 106505) (lf 1143997876692082712) (lf 8560118002699601379364) (lf 106505)) (node (lf 7583686701) (lf 7379409283991684235292) (lf 7583686701) (lf 7583686701)) (node (lf 130856783495310) (lf 8264961095818015064110) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718383) (lf 16846323828) (lf 17114718383) (lf 17114718383))) (node (node (lf 31337759301653) (lf 13087637548) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802505322647) (lf 117658213859356) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441666201) (lf 1008906378532257846) (lf 119311441666201) (lf 119311441666201)) (node (lf 14020088513050675216444) (lf 1130534361642156102) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351843) (lf 1335380) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 1144001175227105310) (lf 4094074909) (lf 4094074909)) (node (lf 876645) (lf 123159664394326) (lf 876645) (lf 876645)) (node (lf 3211559) (lf 891787498379329544) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 130851279847436) (lf 1335429)) (node (lf 1368103) (lf 1015843) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 7084333443002902364200) (lf 8523341871) (lf 8523341871)) (node (lf 1597603) (lf 10402988040) (lf 1597603) (lf 1597603))) (node (node (lf 110511187370117) (lf 3228021) (lf 108864805060676) (lf 110511187370117)) (node (lf 15771984011) (lf 9371756720948718764056) (lf 15771984011) (lf 15771984011)) (node (lf 57729259986953) (lf 8264961094718503436332) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992018976014504) (lf 1130534358286712852) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 83418980840614172431630340) (lf 819744752982736926) (lf 7969885260326791331908) (lf 83418980840614172431630340)) (node (lf 16308936883) (lf 94568469331996) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 1008901982364893230) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663541480) (lf 140748495478820) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 101715094446217) (lf 98966985932852) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719541) (lf 6641602572536254922782) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126021967398977690) (lf 109964048269376) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 141304291655872) (lf 1130538760896692312) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 972855590743834638) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 8264843990133075312664) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728441) (lf 9371765736944066543656) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241445) (lf 1130534357481406472) (lf 15638241445) (lf 15638241445))) (node (node (lf 1946263563) (lf 3539325) (lf 17181491270) (lf 1946263563)) (node (lf 846771849111306380) (lf 8265042148516679974936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502125705) (lf 11543412780) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726061) (lf 1130537656955863062) (lf 15906726061) (lf 15906726061))) (node (node (lf 30238650343447) (lf 13087522846) (lf 1098997064119550032) (lf 30238650343447)) (node (lf 134702859493557) (lf 98966515908636) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415303) (lf 8855301945472603127860) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724904574675183108148) (lf 1130511270958104632) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1286173) (lf 12214362166) (lf 1286173) (lf 1286173)) (node (lf 499739) (lf 783713204902936606) (lf 499739) (lf 499739)) (node (lf 6376054815) (lf 9372026958916594040896) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 6124994647185017716744) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 135249997512726) (lf 1006706695)) (node (lf 7046766629) (lf 8855193843688383250456) (lf 7046766629) (lf 7046766629)) (node (lf 11953940565910847266882) (lf 8265105207707556298792) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7986798663) (lf 1044920335097200652) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671480971) (lf 864774695835664408) (lf 135255500439656) (lf 10671480971)) (node (lf 131404458746023) (lf 9371954879332323426328) (lf 131404458746023) (lf 131404458746023)) (node (lf 15839494340) (lf 1144008871808827436) (lf 15839494340) (lf 15839494340)) (node (lf 132507192090799) (lf 2056272) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118208171532435) (lf 810742495423397932) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 9371810766343270563868) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 123157382692916) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310192311) (lf 1130531062973005892) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10551960982613777399822) (lf 1144021520621748288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 864777995511398430) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348696) (lf 14362001492) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359007) (lf 8560027915313891016712) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 107763280150566) (lf 13355835527)) (node (lf 128104447385737) (lf 7084333434206809341976) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 783720898799976492) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960349040680) (lf 1044920335231418382) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1543675923) (lf 878296495806578716) (lf 7969885242734605287460) (lf 1543675923)) (node (lf 7583834159) (lf 8855148809891132719132) (lf 7583834159) (lf 7583834159)) (node (lf 7584096337) (lf 7896071250339426730030) (lf 7584096337) (lf 7584096337)) (node (lf 7584211053) (lf 2097307) (lf 7584211053) (lf 7584211053))) (node (node (lf 48932092846103) (lf 864786796906020910) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925142) (lf 123155772080156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866687640) (lf 1144014369366638646) (lf 123159866687640) (lf 123159866687640)) (node (lf 14093884496544902529086) (lf 118757658394704) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1351717) (lf 13087244372) (lf 1351717) (lf 1351717)) (node (lf 8389107741) (lf 9371909846634584522782) (lf 8389107741) (lf 8389107741)) (node (lf 942147) (lf 14362312790) (lf 942147) (lf 942147)) (node (lf 3195179) (lf 1062924286098538504) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 9002749775282748817420) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 17046986878) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575583) (lf 8855220874082240544808) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 747682759421771784) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803497552822404) (lf 3228023) (lf 129755526299716) (lf 900803497552822404)) (node (lf 7315234859) (lf 100065759117336) (lf 7315234859) (lf 7315234859)) (node (lf 57730333745221) (lf 7896071249239915102252) (lf 57730333745221) (lf 57730333745221)) (node (lf 7181262891) (lf 10066550806) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321931657349) (lf 89620801552414) (lf 1071964470836330564) (lf 86321931657349)) (node (lf 8929043885775664726162) (lf 783712102706954268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 139649654702126) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 891803996086911014) (lf 16443662547) (lf 16443662547))) (node (node (lf 828746454143238280) (lf 12080930868) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719513) (lf 7895981169550786134046) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321693) (lf 1080969471202066496) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 1130538761970434152) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 107762072190996) (lf 4630683653)) (node (lf 2751782949) (lf 6198817661073102192664) (lf 2751782949) (lf 2751782949)) (node (lf 140750441922748) (lf 8855301938875533361192) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 698136016963354636) (lf 16443547845) (lf 16443547845))) (node (node (lf 11610988683) (lf 3441023) (lf 15972810832) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 1008889885857841176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 8855401020266358947884) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 11141341222) (lf 15906676909) (lf 15906676909))) (node (node (lf 47832447049751) (lf 1144003926154002462) (lf 1108016358136594512) (lf 47832447049751)) (node (lf 134702322458773) (lf 7896026204447548293148) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 900818887158333492) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443539636) (lf 1130522266074546232) (lf 16443539636) (lf 16443539636))) (node (node (lf 10478164998020038606860) (lf 900825483422752832) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1007679) (lf 810734799982854174) (lf 1007679) (lf 1007679)) (node (lf 17114603743) (lf 963880277192114248) (lf 17114603743) (lf 17114603743)) (node (lf 3162391) (lf 101164197019656) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543626759) (lf 3375457) (lf 91270471270436) (lf 1543626759)) (node (lf 3825541129) (lf 6641602569237720039448) (lf 3825541129) (lf 3825541129)) (node (lf 11953940565910645915652) (lf 8855446054063609479208) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 1130485979371716622) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222791) (lf 1080953530968047640) (lf 17181802604) (lf 11745222791)) (node (lf 1071961176664260774) (lf 10201563160) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 129757137633420) (lf 8264952088618760306734) (lf 129757137633420) (lf 129757137633420)) (node (lf 140203907735727) (lf 15570526312) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6715326495144419672198) (lf 900814494413422636) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 9371846795140289593372) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106505241) (lf 12080611380) (lf 48934106505241) (lf 48934106505241)) (node (lf 1112522164304265398) (lf 1130538759554515012) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999903581552459926) (lf 13422362691) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056347) (lf 864777998195752990) (lf 2056347) (lf 2056347)) (node (lf 141302345490649) (lf 15033172052) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522847) (lf 7969741112153366380552) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3195245) (lf 134151559610406) (lf 1122313)) (node (lf 1044928033423917192) (lf 8264925054926368129048) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430036103) (lf 95669054717996) (lf 14430036103) (lf 14430036103)) (node (lf 13282160193960214593576) (lf 1130537656418992142) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 14161191059) (lf 963856087936163868) (lf 1153022670817132582) (lf 14161191059)) (node (lf 7583670313) (lf 6346436651858344083484) (lf 7583670313) (lf 7583670313)) (node (lf 16309215443) (lf 864786794288775214) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 1130504672546062372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 48932092846089) (lf 95663149309998) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515577) (lf 10469998620) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 9371909859828724056118) (lf 761939) (lf 761939)) (node (lf 141304358953199) (lf 130852286480464) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88255274414891845003001860) (lf 14362632278) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 10604216350) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 9372026976508780085344) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 1153049057083326472) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548871) (lf 3506491) (lf 101164465455116) (lf 548871)) (node (lf 125906229469349) (lf 15033172035) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592303) (lf 7379472340983537303592) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 139654083887216) (lf 1892547) (lf 1892547))) (node (node (lf 4899151881) (lf 3244399) (lf 118759604551736) (lf 4899151881)) (node (lf 3154485291) (lf 7379508360984463310872) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 8855247897879028072492) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388457) (lf 1130494775867523092) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1220629) (lf 107212853706780) (lf 8560262118987189125158) (lf 1220629)) (node (lf 925737) (lf 756690507627036700) (lf 925737) (lf 925737)) (node (lf 64327672078421) (lf 95665833803822) (lf 64327672078421) (lf 64327672078421)) (node (lf 141303419363565) (lf 1044925283906158628) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330573028832560971784) (lf 13087653934) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953558553) (lf 7084306415907579953182) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056413) (lf 1080963974449463350) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 17181139024) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335443) (lf 3293511) (lf 9530114062) (lf 1335443)) (node (lf 127005338443943) (lf 139651063988348) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819226783) (lf 98967321215016) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 1130512367248523272) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3187075) (lf 13288210502) (lf 1006739467)) (node (lf 59926403915789) (lf 7896071238244798824472) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 900814489111822380) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478765) (lf 1130511268676403222) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 702645114753925252) (lf 963857187447791646) (lf 1153040265016705092) (lf 702645114753925252)) (node (lf 64324987297813) (lf 783712105391308828) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 8855256909476329340980) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 1044926383417786406) (lf 2007157) (lf 2007157))) (node (node (lf 237595) (lf 864791188510081078) (lf 237595) (lf 237595)) (node (lf 106115288604825) (lf 9371720695450234617886) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101304989) (lf 117660629778496) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 1130538762775740532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 17181081620) (lf 13221568645)) (node (lf 2751782921) (lf 8855148807692109463576) (lf 2751782921) (lf 2751782921)) (node (lf 614467) (lf 8265042157312772997160) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1130493675819008012) (lf 7449944167) (lf 7449944167))) (node (node (lf 774704907278172292) (lf 711652308504789016) (lf 129756868477016) (lf 774704907278172292)) (node (lf 7449468967) (lf 8265105198911463276568) (lf 7449468967) (lf 7449468967)) (node (lf 1044953874296258696) (lf 123156845821996) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 69826438324271) (lf 13153894427) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 87421443301511) (lf 1080956280485314600) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 7379562406379015110684) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 1080962874132299828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975031351) (lf 891820488761327684) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990895282651873428) (lf 1080969474624847936) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548443) (lf 9371756724247253647390) (lf 1548443) (lf 1548443)) (node (lf 2089183) (lf 123158724870216) (lf 2089183) (lf 2089183)) (node (lf 3424537) (lf 127552476479496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 118758262374436) (lf 4765048839)) (node (lf 92919941079177) (lf 8264916047727113371672) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736550504451858498) (lf 9372026945722454507560) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911015) (lf 1130504671069667342) (lf 16040911015) (lf 16040911015))) (node (node (lf 122889) (lf 89620399226904) (lf 7969741127546529169444) (lf 122889)) (node (lf 3154485289) (lf 6641539521041959993372) (lf 3154485289) (lf 3154485289)) (node (lf 14899789966) (lf 7379517380278345973806) (lf 14899789966) (lf 14899789966)) (node (lf 17114718439) (lf 16846274670) (lf 17114718439) (lf 17114718439))) (node (node (lf 7896026205551422750854) (lf 1080958476085649452) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968418983) (lf 1144000075715477532) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691760790363645214744) (lf 105565330604086) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089211) (lf 1044943975603830854) (lf 2089211) (lf 2089211))) (node (node (lf 319523) (lf 131952334995540) (lf 319523) (lf 319523)) (node (lf 4362575901) (lf 1080950779504394270) (lf 4362575901) (lf 4362575901)) (node (lf 140752589668568) (lf 17046683732) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309861) (lf 7305793433487435923464) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 118756651761676) (lf 1106053)) (node (lf 8412490009117514285188) (lf 16107724912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309023) (lf 94569274638376) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 1130481580922486792) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370119) (lf 3342703) (lf 134152767569976) (lf 110511187370119)) (node (lf 15772000427) (lf 8855247886883911794712) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 7084369473998944649260) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080992019110461608) (lf 85222083919892) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 46732801155093) (lf 878297595452440606) (lf 9002983986652628320312) (lf 46732801155093)) (node (lf 92487031301390908245950482) (lf 6715389547731715719196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 117659421818926) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 1130534359360454692) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 101715094462601) (lf 864790095440904244) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339638497305) (lf 92369580261406) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826971) (lf 900825484228100160) (lf 1826971) (lf 1826971)) (node (lf 141303419248833) (lf 1130533263338471512) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 135249460641806) (lf 1409359877)) (node (lf 127005338427527) (lf 7084252369413516525592) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581121) (lf 8264961092519480180776) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1044920334828765192) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3416479) (lf 130855172161606) (lf 11476787339)) (node (lf 103915460010125) (lf 864774699660869656) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147973) (lf 9371846803936382615596) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429734148749317144620) (lf 1130531059885998102) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 810733705035423876) (lf 10603487262) (lf 1044953867785797712) (lf 810733705035423876)) (node (lf 101716973740197) (lf 7379508363183486566428) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 864790090139303988) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329169461) (lf 1130537658029604902) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302683) (lf 100061195821110) (lf 1302683) (lf 1302683)) (node (lf 864792845495894168) (lf 7895990176750040891422) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8523620447) (lf 9371954901322555981888) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 1152998479547695112) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3342681) (lf 10066984982) (lf 11074183301)) (node (lf 57727112241161) (lf 7379454317788934766616) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728707) (lf 11274977320) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 1130511268005314572) (lf 7986864231) (lf 7986864231))) (node (node (lf 3154370575) (lf 819744752580083736) (lf 17181638744) (lf 3154370575)) (node (lf 131403384971431) (lf 9371909843336049639448) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832672909) (lf 9372026947921477763116) (lf 14832672909) (lf 14832672909)) (node (lf 13503584177088541540398) (lf 13288824902) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 118207768879239) (lf 783720904101576748) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508519) (lf 8855301932278463594524) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 8855401024664405458996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 972885282054144068) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551816850382935736334) (lf 13087801408) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564827) (lf 100066161770526) (lf 1564827) (lf 1564827)) (node (lf 53332690018385) (lf 1144024264971616328) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440925) (lf 6125057697579801018376) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3260771) (lf 135250937036836) (lf 13355786375)) (node (lf 128104447402121) (lf 9371720692151699734552) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736550504384708614) (lf 6715398563727063498796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 85221681266702) (lf 1908841) (lf 1908841))) (node (node (lf 5435924489) (lf 1144021517937393688) (lf 1153022670682914852) (lf 5435924489)) (node (lf 4362461225) (lf 711654508668895260) (lf 4362461225) (lf 4362461225)) (node (lf 62128917192777) (lf 100067235512366) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017710) (lf 16510050422) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 48929945346069) (lf 94566322036780) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968320663) (lf 963856090486456348) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622395033) (lf 1080963973643927606) (lf 123709622395033) (lf 123709622395033)) (node (lf 14020088513050138345532) (lf 1130537660177088582) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1368227) (lf 688195) (lf 1368227) (lf 1368227)) (node (lf 8389107765) (lf 8265105202209998159902) (lf 8389107765) (lf 8389107765)) (node (lf 876647) (lf 131955757547606) (lf 876647) (lf 876647)) (node (lf 3227943) (lf 7969885227341442498568) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 134149814779916) (lf 1597573)) (node (lf 30239724216359) (lf 1335420) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523341855) (lf 7379481348182792060968) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 16845438984) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261111941) (lf 3277173) (lf 13153992772) (lf 110512261111941)) (node (lf 8633859947400709554314) (lf 819738700702728216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 100067101294636) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976939) (lf 1130537656821645332) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657363) (lf 864780749256523806) (lf 1153030369411907652) (lf 86321931657363)) (node (lf 12282388627) (lf 774704906136551452) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 9371954891426951331886) (lf 1761367) (lf 1761367)) (node (lf 140753663525096) (lf 1130504672680280102) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 119307280490633) (lf 98961684193332) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107974313) (lf 7084324430306089467934) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 900825486912454720) (lf 1810525) (lf 1810525)) (node (lf 1157564758318907584) (lf 1130533264412213352) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 140747018469390) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 85772107743256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115624304824) (lf 864783493069537320) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 1130537656016338952) (lf 16443613413) (lf 16443613413))) (node (node (lf 3020136461) (lf 3359103) (lf 14496235600) (lf 3020136461)) (node (lf 1062952877763674276) (lf 8855337958876459368472) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595147913) (lf 94566322176044) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175177957) (lf 1130538756467507222) (lf 16175177957) (lf 16175177957))) (node (node (lf 47830836387863) (lf 89620801880094) (lf 1108004263508508752) (lf 47830836387863)) (node (lf 101716973625493) (lf 810733703155580956) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 105565196386356) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443654372) (lf 1130512370469748792) (lf 16443654372) (lf 16443654372))) (node (node (lf 10478020865789331144716) (lf 13087719478) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1007677) (lf 9371729702649489375262) (lf 1007677) (lf 1007677)) (node (lf 8523603999) (lf 12885917760) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 7305586267904576503816) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3490139) (lf 17181098006) (lf 1543577607)) (node (lf 31338833158153) (lf 92369177608216) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953868501719538221060) (lf 8855401018067335692328) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7986798631) (lf 1130533258238197772) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222795) (lf 89620398899224) (lf 17181769832) (lf 11745222795)) (node (lf 131403384938639) (lf 131951596797976) (lf 131403384938639) (lf 131403384938639)) (node (lf 14765555852) (lf 7084360467899201519662) (lf 14765555852) (lf 14765555852)) (node (lf 16175194343) (lf 14496235547) (lf 16175194343) (lf 16175194343))) (node (node (lf 100615985488007) (lf 819749701120606252) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855654) (lf 900805693018800156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 131953475846196) (lf 48934106603545) (lf 48934106603545)) (node (lf 1144050111280365782) (lf 1130533261996294212) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 86441664369572064459407374) (lf 109956800512067) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056371) (lf 8265006123018195828766) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 117656066375764) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408159) (lf 1153011673687425032) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11140726822) (lf 11208417415)) (node (lf 128105521160329) (lf 7379481339386699038744) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023060679) (lf 7895990184446622285868) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 1130531059349127182) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3422724115) (lf 878297595318222876) (lf 8560262117887677497380) (lf 3422724115)) (node (lf 925743) (lf 86871887822876) (lf 925743) (lf 925743)) (node (lf 1513271053890756680) (lf 8265006131814288850990) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856913489) (lf 2097403) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759285257) (lf 864786790463569966) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 131951865233436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311374549144) (lf 8265105215404137693238) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902398014) (lf 138003205521488) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 29140078370853) (lf 139648916504660) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559221) (lf 123155906297886) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 139652339056726) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326251) (lf 1098953083654373384) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 140746884251660) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 17046683715) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114341567) (lf 95668786282536) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 1130494775062216712) (lf 7047258181) (lf 7047258181))) (node (node (lf 900812293645844612) (lf 3252619) (lf 130855037943876) (lf 900812293645844612)) (node (lf 59926403964941) (lf 819738703387082776) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933166948361) (lf 8265006130714777223212) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 10403102742) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339658901) (lf 86867056287774) (lf 140750642348100) (lf 99516339658901)) (node (lf 1482805) (lf 7895990175650529263644) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 1144009971320455214) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880275) (lf 1130512369261789222) (lf 16577880275) (lf 16577880275))) (node (node (lf 972861642219094152) (lf 12080144436) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107875993) (lf 8264916051025648255006) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389369941) (lf 12885590080) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 1130534364192292972) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 9932767252) (lf 4630814725)) (node (lf 31338833174565) (lf 6346391613663047041048) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441922744) (lf 105564391079976) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547813) (lf 1130484879725854732) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049477) (lf 3506559) (lf 16375513168) (lf 95118293049477)) (node (lf 1062952877763625100) (lf 1080947480969510936) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906121) (lf 117659287601196) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080994218402152620) (lf 16845684774) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 84023517546404981246148614) (lf 1144021518340046878) (lf 140753863868496) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 8264961085922410414108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164759) (lf 109963242962996) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 1130531062167699512) (lf 2023543) (lf 2023543))) (node (node (lf 103914386137229) (lf 105558753960000) (lf 103914386137229) (lf 103914386137229)) (node (lf 94905178124558540946620442) (lf 7896017198347805163550) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321375) (lf 1080973869248577608) (lf 15101321375) (lf 15101321375)) (node (lf 3277079) (lf 107761266884616) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 101166076067876) (lf 2617368583)) (node (lf 7046897705) (lf 6715389545532692463640) (lf 7046897705) (lf 7046897705)) (node (lf 15369576645) (lf 123156577386536) (lf 15369576645) (lf 15369576645)) (node (lf 15638257863) (lf 10403037198) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745353871) (lf 1080947480969371672) (lf 135255903092846) (lf 11745353871)) (node (lf 1071952929991475342) (lf 139648178307096) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14966907023) (lf 98967723868206) (lf 14966907023) (lf 14966907023)) (node (lf 16175194287) (lf 16846225512) (lf 16175194287) (lf 16175194287))) (node (node (lf 7895918115861830975622) (lf 900814488306475052) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091751) (lf 1008892084881096732) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 139650057355316) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050110474928310) (lf 108862053679174) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 999903581552459918) (lf 13423370312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9224227824150015983770) (lf 9371810767442782191646) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345474265) (lf 16107044948) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178789) (lf 8560036922513145774088) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1677795335) (lf 3244397) (lf 135251071254566) (lf 1677795335)) (node (lf 8560118005452542083208) (lf 95667712540696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486466154191170060422) (lf 783720901484331052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 1130538755930636302) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013723795) (lf 1080971123422527516) (lf 882796791798988838) (lf 12013723795)) (node (lf 532525) (lf 7895963154052764991516) (lf 532525) (lf 532525)) (node (lf 14430134419) (lf 109962840309806) (lf 14430134419) (lf 14430134419)) (node (lf 7584194665) (lf 882795697320525860) (lf 7584194665) (lf 7584194665))) (node (node (lf 10330428896601853558792) (lf 963865988708352046) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558581) (lf 139648446742556) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 8855446061760190873654) (lf 778323) (lf 778323)) (node (lf 141304358953151) (lf 138004682096720) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 99517413531813) (lf 14362001475) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058205) (lf 139648580960286) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 15033401440) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 78074720927756) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p36229 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202c414846a8a9b1134258923c8a97152c2c5854ca59f142c22d52cd8af211c42ba52cb8c7a48fa8b2c44b22c94b261aa87bea58f1954291846ca58b4a9c02d887b01161ed642d87b4a587064403580a086f319a4037847e86ef0ddc1e58378a58318c4348521d83ca487295fc737062a1cea3dfc1e70f7d4af620f9192a577058c009809ca573079c1a7824d043e494433d52b78a6e11fa95ac013001e0572959c00f02bd1efe3268063043d0d2644587be868b0d241e18344a56317042388544a37701ec8dd52af829617142a452ad8b761792955c5c70db61e028e2c429238942260b28d3907e632020b2c3e907c60f94645416182ca006c0b0505fa556417c83482572111417e12d826320bd4aae7e38fbd04b23ee2954d0e320e20c9c823503b83da012c106503995220e4469b473d8e7a4104843816d20a11cf639e903b02ea40e239ec17b02de412a39dc73d0bfa1cea8b5c021017645aa953c64b0cf14a963208212a54702b406341df878e0f042df81dea5430354015529f8d82139211cc423084e08e294ec42106e14a6e07d815ea53317e42fd86eea52f16342735295835e485c0ee52938c7246a2948c64d00ce19e43cec79d10e94a3e07d812aa51b02b4070528b8b8216523afc7670f291d6e3ad86050ebd46060d791810b294a260f792878cd608e2942c5a524414a0e20d91cea503160c27245e98b7613920eec5c903b9179e2f485830bcd20261df8817101149fe1ac88bd0fff22943ff527d8cc61df43ac527b8db61e528e3c427238d49e63ac875706de151a0e4c1ad039149de2df85e2912722a4449527583e20a340155273a29e0e9c0925271869e087a937c41b086d1e763ce882108d549b600e8616a4d71964235c44508d549a6222806708d9225e4458896a4cf0c441ef526580a2049a931c1ef0cce185a930d1610f61497e080852f0a0549762dd84e6a4b709ac333806d046949660349218a4af22a43d952558cee494e10e9251a2c221d2419c85b1065493e0789016a49b208445387b0a497129c2468e26a4930a2c16d52479e860c8474b524580d2139a921c511116220e64528838a4831bb407084e6a47f112c25d923d808e118a91dc6170ed248e638f8594a46f17343cd48ad89721a323d4c8ad0f5248d642f85d4a4670f9c218445988861162233c44508cd48c64538820a45f48bc83d823d20d148be12a824920b948b62c484d683f707940fd522b80d60272914c069244f01bc27352258cb61a3290fc769243d488e221861f09321162910c5bb0bc5487e38e8594a43b0c84310803b03f9486e30f849d0cf1486614580af01c13ffe7ff80f101ca409a7ffcfff01d6403290bc0fb024d48562e5842b0f09459e2119166a4271d9c2e187550f0548460d4840f026a074a907c86510ce204a906c1af03b9482e2de87670f1a107c3c252098a5211063d587d8825f069c2ea850d037504a60948013025d10fe0f680450c7e0ce41388210814b11041e0843e8147029400780a2a40f175c3bc9205916e2172901c8610f8f22943e3520188521e1a8ffc1ef06c209b411b51fd8df2191c33d51fb8c4207ea8fcc53508fd47de3308236a3eb02bc16680e0a3e70c641ef51f186220dca8f7c8a710e947b607d81628f0f1d9c3c34801911620028f5c44b03da014c0154899a3d219e23d1c7a3113147a63f08876a3cf216c40e47e191521f828f2c0fb0fd3013c19e812a8f4f1e9c3f440b1836602c28f1c6650cda0b728e9c20100551ebe3ee85d70f5e21a23ead1d30fa9478636082e0a3bf19248d651dd8ece08e4333866b0f0d476e3358236a3b307bc11c51d781fe05728a2c5a72289475606f82e0a3a722e442e51d181be473e14582e0a39b138485351cb908e175a8e4c3a7232d471e2e481af01be077a8dbc1ad236d47163b385c70dda1e128e1c1ef0cda08e28dac1ad23691eee44587ba90ff227c43f51c18e361cda8dfc5a509ad46f6454881aa37719b411b4841917221028dcc7cd10bd211e8ac885e908b219c42347ab8f5621128dbc5a9236b0fec0e44005800e0014000862d08b207f48d9c81d10b61f9a8d8c3f92315213640d88a91099451e2d49146a35f1fec45287cea35b001c000861f08b219e48d5c81b115221da8d4c69f0d7d469e3fd88a51161469614582dca347197434651a185161af410182b68d2b17e43ac46938d2617e434a519f8f5a22ca8cec0b30d4a462a8cdc6630eb145de1f89176a33322dc455519787f210da8cac3a7086d464e1d1914ca3230dec1e982e4a31f03040e4518d83e207cc1ef518b85160aea8b4c76322d146268b78430a30f203c3e6c8af0f9946160ff918387fa0ad28c0c10103b945fe2278594a2fb13ec294517b8186082415e5179865e45ca8bbc5a30d521dba8bac31122e70a2c1fe83dea2e3069c2d181baa2df4564407516d87fe047c0e3516b839207141ff812aa2d3168c3b65167835e05240ee51658c7a118a8b1c7df22c3229c3f548158f5e20528afc42908361e4a8aec0fb0055456e0d781dea2b322bc4565157901a455645c87d4a2a722fc3edc8670fb522de45c88b6a2a302cc15d514f874245361fb8436a2970ff415b5149916e22e44065147835a03148a2c40103911eb63d687d0838f06b40e345db834e16741f381ba8bb306a42d8840903a515ee2ed857b0bb1) (ReplayFast.packedGroup 6 0x49e63c780a4a4a716fc8ad51fb8b4e07128f7c8290fe608728efc7090d2543d62dd84eaa1e7199c11a50f1a1e243d424190f2a1e3125c24590f0a3bb1724215915a801b1eec006518f82be058c21191778b92456a45cc66d08fd22be32f847e915b05bc989412f8b3a04ba427c16f109d22a63359278914b01c495d48a18c9a4ae2448c4952589222e32691ee90e7186c98748718c9a494a437c64d269d21b6331934890cf12748ef486583de477242dc6f5265d216603392c690af019c98d41e583ca47ea42ac633115906ee0d381ba839f06a40e741d5835207523b8c5a9231d11763b1877083f307940fc41fd83ca07f20dec1a7037906de0d381b68373069c0dc44558886115222bc44308ad0886221845c83af06a40eb41d38352074a0e8c1a903a1079e0f382208433079c10c446d888a11b210ec1e70439086e0f3821a8eeb1d943ba477b8eca1dea3bbc7650eed205e3b191768edb1d8c3b6446f888a11ba3b7c7630edd1de63b287788fbb205c3ee47d3902e1f4a3fcc8670ff120f643388649017219c41e47c990ce1f223cfc80b0f3d1e9640587a48f6f202c3db47f590b61fd23d0c85b0f41209e42d88269057224441540f9914a03e23fdc8a50ff51fde45787f68f7322bc3dc4805917220123fec8b90ff90c3e445830e90a7222c450428991520a222fbc8730bed214643885f6905f21bc2fb482d90da17da2c0c8590b01201e42a8580900b21442c047f990ae16023fbc8530b01132e41784ca8feb20b426543bf900e0efa3dcc805077d0c3e3fc830e85131fd4144479f8fee0a2207cc7b901f100363cf800c8f431e8400647a58f4a00329aec60b0d7d0dae030836aa6b7169c93b52ed80ce4bb21bcc44d06f108e60f78238a54b07b4952525f889e497a955c767255549ae033926aa43b096490e51978836465a8fac07323e945160d69144820b06c408247258ed21c9214bc1f1052d1e063b387808f071d9c3c147858ece1e1211ac1ef046908ce0f78232838706b40e141c5835a07120e5c1ad0395084e0f68212842307b4108420f83da083a118c1ef04611a8e3b586a288ff113423f431d83e60c72281c44f0a0508360f6820c83b706bc0ed41e1835e07820ecc1af03b145a61fa916886df01dc1b753358b8e4cd2903c669240d47fe03b91fea427109490952158ece48528e1c07b23854b3e1e983cd06e5476e0a0802aa377127496742bf84d646ea10fc64d03ce476c10f42b985720f1415f53598dbe1c422f6c6cb0bda19d292dc6f90ce9495601080c6a3df092492a5175896a113429a83788fd7192c3f591ef254d1f46210917485ab1f441df8867100d08de135806d03de496c33382cf05aa08da9abc31f02554d56036826b25e51fce40587f2a6671df43ad530f84be4cca410c24d261d1fae0f384450fd6208410f846d0696145c0b14237846e4d4e1ad83dea4a709240f391fd058e494a92ac1e7058e1be492a5351a4a219da91ec64b24794bf6325879ca59f00f490d91ab259d1f0697e87c0a69f093493891dba4a219e21b7c1ef06de476a96ad2d50ced4d362e484e4a2d716a48b552f383de4bca9a5c85f106f22bc41b52cf8886187c967533b888a4cea9a4d2d90ead116e221845aa68f187433c534583ce087a987c1e70c9a4c3a943c07703de0dbc94353438c6e47029a0c64b08d546ee0f791baa67f00bc0bc808aa67b035c015533b8a3a11b2969c1e725a546ee1b091baa673187c32386f90ced4bce33592f2a66f46ac95353358dda4802999c6ff0ced4cae0ca932aa56f01e495b533189be1652903c44d00f2150c23f486b8d9617dc44288a910d5228e2d79206913f157c56040098c9e1a5c3a4889b114622a4405886b0f8217dc004813e90fb22a443e4887913e221a997c2a50c4a4c2a994c65900ce079c1639328a65b065c995c04301414ca634b821d111f1b2c3f9880b111d4ba631992e8a64f1e24992c5bd0bc9200e45c8803077d4c8e20f878b08794c861fe83468bc316ec2f0531f818a049a98ec71b0ead11a62228468a6370d349765319832e229e021809c90972084453884b0acd4b9603392e525d94c5e0f791baa61b062405051f783de47da97ac06726194b9697287f2909f03d4285813f0ace1f04405884e88c7112c231481b903622a403392f4a62b1964033923ca5ef198413784bd25ed4c4e01e850b01ea116c09f88190f7b229c3de531186a21d22987c34d043d4c3697192dd24e14b9e973808aa4e3079c938530b8d2e1aba984c7210eb14c1e319868ea60b145c3ad41dd83ba4a32981c0f5027d4ade32f844d09664ada980c6070c1200aa1aec35d07bd4b1e2228355258e4bb496ed2dd104d4bfe2678594a3f3113432e84b323f10dae328846a86cf0d9c1b583dea5fb202c45152fb915221ac2fb481d83de08da3d1c7a310394be632f84af25ef18cc34852f5904649aa938c65724e14bce1b18236a3db062c8f652e988964ba2978c7cd0fad495e92b881aa5df06fc09652e980a24ba2976c1e70cb2087a8ffc66123fd4bae225863325d312e423152e78f6e4b96405882924d54b8e22286550a3611b2970c42b0b96483296fd1bd104548f691e87f2a5bb216c3f852db8cc61df493e92d98c161bba299c5330a5f14bc2ca52d78cf24b569188874a5a70b1c10e52d1888618a4284845aa47b)) (q (ReplayFast.packedGroup 6 0x53de2d3916ca9eb1cbc6e054f38b3e3702a78c10723f553be3c785e6a9db045ca75c4ff020953a620d9194a9cf0fdc1d1843aa9cb01cc11854e3a62e13a2a65d4cb116153860a88374a9bf105c2db8778a9bb047c0e15495820e5252a6dc41b23254b6630292d8a9b3169c91054d78b4e4c963c69324a9ab03248f054d38b4e4ab2a68c5a5264d533e11182dca99b1cbc19554cb90721452a64c22b2539531e39d9140a98b1d343a994c38d721acc30b54c188161dda9dac419276952fe1f7872f0ed914a64228528a97b0e6c21b54bb83fe0c4c19f54b98b4a178aa5bc1ff067d52d63628778a96707fc13c54b186220d0a887c73b221d52be31c8462a95b1fe445954a98b4e52a2a55c7890bcd52a68a281c7009202e408b802a86570fbc195876c846708cc8e186e709d1529e3338232a94b1b7421482dd00e60b82a51c8b70ef1528636f82dc907f1f4c41f549f8c760842a4ec3f50b461a943b7549b823e0d0aa4cc1ff0681525e1fc9470a92b1c9c1a154938ad64882a48c073005552362d3948ca91f22cc41e85d0a91b1e3c956548b8b7e459aa44c4170eee521e8a981d4a90b02cc35282baa90722dc3bb54818e8e37ba8d3c10b03750cae8d3832aa8ff0d1ca3ec3d3056d51ee21b9479879a0adaa3bc41f0f1a10f2a3ac7f9117d51ce41c8510a8e3106c21e546f88360b82a36c5a726f951ae3a38776a8d30e9c0524845908a22fa3e2c7cd0f89453620c839522990836027820ca36b04c439f8374a0b3088c16d4fdb8b4e46d27dbc5a703913ed682c8fb700ce01947da4fb7a0b23f6c0318fb6a0b3015c02c805b20b1493602c84930cb2022c926846ca83b18b4a0e546783124a6aa32c25128b9518e31a9461808a083aa2fd36d096e0544050536d896e4db2a2ec03f286646cc968515d80e24572a2dc65904394efe03993bea8b3193431094578e0619da622c50f18892e2628b834b171143ce03990f2a8ab193433c53f3805e127c9f954538096083aa28c81b08b150f6320943ca86f013ca1b53578c5a4d5aa27c5c522b551361348210a5df0124977544b809e18fc19e8210a8931c0c2f55447895a118aa22c6212839510e40784308d431a8414b54418de217aaa1fc6210c8e1be49fe941ca87b014c23145318a6214b42ca47bb8f7607f237bc6470ded4f9e02993e6a87701448b254398c5650729f3c26927cd4b4e32992d2a86f09cc31a9435866e0842a19c32328651b3e318868c8d9b1b342f786cea86718ac0fe54318642308aa17c62d08b150b618883748f771eec08a542b8c6612e434854298cc218d434854278cbe50962598690a84719b411a53ed86664fb2a10c703091a19daa0fc19124554c3e034930ea83b00dc15081faa83700f419081fca83312fc02282752585505e28b846ea82b018c1a69344a82720e440354118c7e08429fdc03f090e4fec0fe540fa7ae21daa06c31108420dd2a05c5830a9150261fe918aa80f18d425b94058cbe1a42a01c14502095006035818f01414ffe13a804500da4f9a928c635041d486e124938324a2486a9fec7e110ee19da9fdc7e110ee4a9a9fcc03f0c5a4fcc19093f7903e1e9c0fe53f580ce196496953f38a16116a9f8d38d0fbd4fbe9c78676a7d3095424e93e8a7db0abc10651efa3de11b29f5c51d091611b29bbc65b26ed4fa631681fb2366116a9f3c6610c6a4f9640e823504221f4410753e38c8208429f0c3f9086e0f3415d53df8c82083a9eed33b0a3a212a9edc06b031e026a44cd21d0c4222629ecc5c109d54f5e3f081fca7ab01bc25b809e8fcb172490647bb8f761f929e9c047097a027a616c37d06ee0d3461653d1823e4f3e1ff93cd8b52071a9e5c03f0c424f2633b8877237a11629abc03f26ae07f296ac64d25a94f1e326824f04394f1632c8067058e4c4a22bc03d08ad4f0e35d8710a66f187c99b9384a7834a0426b53bf85ae4ef633391d8a1e70b5c87953bb8056054c0705361a6c24e129dcc42306e94ede280872102094cee032933a94a3097c52853b5873a10da9d9c41908714ec62ea87f710bd4ebe12f85eaa75b0c4419f53ab8cd608d29d4c8bb0ef14e9e1498616a74b0b841e98291005604142c584eaa35746ac2f553a3820a00aa9d0c58f09cd4b7e96f836aa73f107c21e539d883a10f29cdcad70ab637ba8bbc41d22ed4e6632d862f0e0a1a3a9cbc5a926f9115e2858456a72b10941ef53938f9a176a9c8c61d0ce54d7e30d86fd0ce520860318820a5ab4d3c381935e8def11ac37b92d4a71f21d49c6d23124d54b5e325846b0c3e4b5a9c5c5cb22b54e2630f8678909b213422a53878b4a13529c2c03924453116314845a97134d1496e846c949f293c622813717114e0e162821ca7030c441a0537f8cba1a429bec3fb038d4dee1898104a6f31b7c34953778e121a3233ec67d20414dd6137906380da027a33ec0eb20c919ee831848320c117ae33e85eb0cf54dce2df81daa6e318e426d536f9b8a04f46b5536d80de22ba9b5c04726d318cc23153678b960782780cf011e0616528c8c42123214d961e9837aa6c717240ed5361a3564d229afd25126914d3e02f82c50c9a08729a4c61f0ced4cbe332847ea6374b7497652b980c24ae2989d1ef24d54c3e0c8809ca58f187433e518f81f6463a962c58b09cd4aee93c8692a57349ac32c82c523dd) (q (ReplayFast.packedGroup 6 0x3a7c1aa8ce68f6301240268e230f6203cc74747b1809a55d402c802d109639b43d987b1237a4584969845900963b843168d231e1939b699f80f31ee9348e317869f0e0a1ef606186be81033af404080550cbe003c71e804b009201344258ee10f7a03cc691826d1c923e1a691cf4b1d1e419479c93f91ee91ef6007862f078e0f548fc92b709663c5419f957301e63a3c8328f831d563ce419083511a45020602a800f1c7a012c024804d1cda126c770862f10963c847478081010e126c24088af0a2e55d483291f9256e18b47c18eab01ea3c5479c941b06a21f7c3de813e9e2b09b4a134e6d801e38f40268e2381e63d2a02ac07d1dc23d9c02a84d11c463b7240fc1ed009600aa02acedd1ece3b84079805500663b0a02ac0f300aa3c547b3805501e6207c2268e6d2b1601347a54e6d80aa03cc40f8f1d036206cc79391eb20ca3df479086211cd93c9eac080e71cd13c7603a8e6e9cdb0164445481f81e601547b38f1510963b8440f8e6d10ed3c562708e6f81ce39ba736d1bd1cd9207e99c8f7c80ab3d9c770956b00aa1e9e01984d11d9101564258ee1035a06cc02a80f3018e39b414c82b3103e1e9c8324e6d9cea3b0a02acee1001e01548de8e7501e63b0a02ac05510464d047674055836606bc02d805900aa3c7473682d701c11e9e3d381e49d8713447a54e758c3e116271dd1cb0edd211e423876e90973b8411d884b1e4e3b0c4278e3d022a01cc793884b04c2039c73a484baabe212c11d884f1c7a003c928862f0d761a3a427c04b109d212e425823b2aa6198478a8e491c753c5642595530476094c3308f151c9318bc9164e199c923864717537f8eaa0dea793c84b1c293b0e75c825b1db939267248f2704823c1a724c24f04b63be270cce1d04863862722c1890135213e31d82b3041d212e4278ebd00da212c11d8e3d2aa23912427c84b048a3b0a425c23b0b1e164cac98169032a066c0c7959726fe07bc9798e490a9255e442788b91e9e3a7c7678ed91d023b2477780651095213e0f78e49031e066c0ca81b10366120404a930100562074226834b1d3e3b3c74080651d923b6428e884eaaf3066c2c7818f0b264bcc2a4936d2af14dfeac9818f033608ec2c785932af6493431784b726fe4db2abdd57b2499565e11d806900da01bc926858f2b2d55461599550ab2f4e642765593ab26565600780411c7955b60d881b32ad9564eac89592a74301a49d055938476026aac8c58f2451495e92b933e8f7718ac19387baab1f1224235481b903650baac6c041013d562e0d881b303de01ec0155589835a16240d980c7009a1352ac1c1b10366560aac3c5b703a9561630d824f0ced508e2d183f50edd50768ab8430a7fb01eca11524d9dba092475e4115848e0984793400d801a04527c5c1730a3a49327b3ce3d1c8203940768e5f00d238527b1c03f0c5a4ff4a0e4f4f9e9e3d9c243849d1ec53d3e7a38f5309223d3a7b3cf8b1ecd55b62ff860100553e2e2428f8aa7fb46cc22c4e55a88a18849fe4e51891a12647a34e3d8b12394471e81ef1ca9555e22684e4aaa30114aab522d8e161a3a722ceb904a23b0a71ec3d9079e06cc0d78e3d1c8a0b740704e459c7a39149164ee59d7a0b1c772522d89c23b3a71eced301e238f272ac4d71c9306c40d9844b008e00aa71eced301d638f2722d56d1da63944aa880f108ca163c7248e45245a561472a84bd244a1392ac2c23d091a51669c79458ab0707b4022802aab030f641e781b3035e038427082dcaaff1194ab5557d874a09e2912c62f0e0a4892abdc23b0b1e55e69cc84e4aaef19843475575aaea3d3c24d8f74aaeb127c2528f4aa6ff4dfc2a45573879e0f548fc92b706e9556618f873a9097142c425550d8b1e13b28b1d16325a538a6027950c9c47388c25095589c4738a424c8e229ca3394470a557185ae3be2ab7c361050555b60d88589036647ac26b556b8b1e1392a22c255288955a602d846caacf1a7c93146798c9219e2ab2c2090569558e193899caac3092c0be808aa60306c40d99300aabf163c32d865f09c9479e31787050d191bce3798674910322048f384589ca303cc0768e50aabb16c4a8e530382d64c0aaadc661046955662538f4aaaaf06c40d9820f03da17fc0155555881210c2aa9d553047a094c70e55539df2091c70c55518b12136aaa7c7e110ee19d2aa6c13703a1212e28d884b25c5552e111839f0501552635886b70c2d551e227844d0a8d55162cd91890edd550e3ff8810aa8307c40f782daaa7f16748d3553d88c21322a9dc15502b200aaa9cc5af0eca069c2ce87f6aa6f15e42a5550d867a5432a9ac29105c154ce22584d4aa63108c2e2815b241954be2d685af1b5154b62ce951483b717140a581daaa5717140a5920caa53108c0ab81d8aa4f1674a8a9525a3721752a91c59d2a2a46e42eb55218faa15eaa8fc0c1039554760ea951b8faa1752a8cc8b722aa105ca6f81d50d82032427655178b8213b2a8ac3f1016e06f25efc5af0b622f7aa89c22305bd544629884e6aa1f13ec2ab8514aa1b18fc109550b873e08a413c42e38b8211f427642df85c60f3416f54dd87fe5372a84c6ed0f2d541e1118376aa0b1e24a7cc6dd29f153863aa94e0aa0734fc1bf8d6aaa03088ca7fd2cf05b952b6a5694bea9fb053c0d154fb884a1d72a7cc4290f09) (ReplayFast.packedGroup 6 0x35fc6d6517980da08c26bfd5c52b821a941f4837d0ece0bcc18495b51a220e5c2148d7f22f210140598431101e1f3478e95c6a2f30a2c1fe805522f20ad2ae3c0c516e55716add95c0ab8702bc14b55c186120bfc66255bf856e56f619783deab770ff417983092b6a34440ff957aab73172c2158786912f1cd444b882eab6f167c354876eab6b0c141848c5cab671d3430b55b18446026414055af851e1a8aad6c405231156ae40a8430ab530d9490655a78dba1a2c38855a58b6a0752ad1c401018a0aeaad0c0cf039f04d40e746e38dc61a8aacfc42307bd567609e85b503a5566e1fe81ff1e720d1aaccc5a32a29565e18282f305fe318c68b8cc903fe5656145914aab274f7c10780450991564640b85a3233e5452ac7c3d30579562e39492faab0b1b4c36b8616a7730c449dc558387fe071aac0c0991dc155fe1fe820b2af70a2c15b46d58daa1b6430b545189e65142abcc48325f9486e326921a91471d94451445b890e116a72fc48d1cbd55d63269584aa8b0fa4aa2556180b255829f4c03f27d11bde24686f6a7f718b49fd5337891a4cdaa10c64b28414d8624c9360a5ab126496a52d7890e4b5a8b5c01122d552d620a94b49ebf16b47af55738c3a19e2aa6c05b2b1d538621294e0aa170234a85549b8b6a5532a44c5b7291152661ff949aa34f0fb48d3543f87fa52629f5c255287d4e0e03293ea8357017c9c140f9835603e2187c1eb061d1e7e0f4879e851307a414444cb888e132a3fac4470fe952462db9490a7ef10449fb4f1d87ea3c72ab8c5a509b550be01f942ea8b7019ca2d54bf8b3e52fa622c03d1889519e0359466a89b18d4a2653ed80964fb29a7c249269d55b620e92528ee306b43b8555f8b92078276cc63b1db15546226958aa7bf014c9ef546384ea518a45cc07b11714a9602992a4aa1b1074a9554a988521ba411391a4a92b0b24a6f5491882e1ddaa3ec3f50b461f348ac81bb292a45a2a35c59f021a0fd40dd541b84464a729fbc5b328d54f1e2d09514a74316dc8aa88b726e3074c1a8877683c3109c06f81e0a6cf13942ca93578cd214ec23f53518b5e1752989d37109ad4c0620094a8a4db089c36c91a4a45b21742ea52258f364712904c5ad0b3a17528fcd20903a500d61e082b6801b029c01a800ca3cf16d409b81d2a397156c2bd50598b621d942eb88a310ba1b048aa92831f0f03240ea4f838b7e1e3c2f24f7d8baa3dd690287769ebf154c8be4f53884241627a7c5cb08561e0a7a5c14908460dc27a3c6db24293ce61e983c303fe0ada793c2dd05c202b4a484f2187fa51f41a04f1d8b4606f278cc3cd07821aec15d4f1580e64a2277ccef909d53c1e03a928c9e030144a574eff8b52072277cd28d1dcb01d42724ee183fe0a0a76ec42b26cd3b6602582b304253b0e26685949d7b099497948918c6e559a22dc0330c3e2244325861f254e00cc43b8875237a48c422d85572ad108e611c920c9d5701649e342b18c760ac41074e9f8fc24d5a747c6330a9939be03580fb0312058a736c13702722f3a734cc1f05e630fa40fc1b10366207a731c5350eb5397e03386f6843b4d4410e40818c3e1274445405580aa020470a467d9d923b642428ece810356544258ee1036206b40d98081090219f471e80c71e02134414c8e6303de00ac2268e8f1cbd398eaca81b3035a19f471e80c705323b842688f010102120442581af1cc64a34ac082c11dca348c77c4e638cfa38f4aca8ee11e02020424084d1036606b406382991096397e7378d231cc519f604084812b2a3b84037806d00d23d9c78084d11cd219f2040cf672b2a02047708f0109a2397c980806f00da01a433e8e691e9e196ca864e69836606b406382991096348c7344e5f9dc256542688f01010239b4ac8809f013a3aac226958b2b0209ec0c78edd1d7a397c74f8ed91d921934031921a9d573b840d981ad018e0a64780808110963d3c77f8f071ea6348e3168d229cdb565477081b3035a031c35e8eaa9ca318b401f8ec281033b84728844d1cda565403784b52b1655b49808e3d2b0602043468f0d813a027c0cd827a9d5702043464e5180aa38547558ee12b2a4e8471e84d11ca238f44258ee11e023bfa728ce511ebe121c7a54eab9d563b72747c58f1d1e1392780c1ad03660acc0634e699e8e3c6495c8e689dff06b40d980c70532163c2c48593035e3bfc30f8d231e024194325942110ea398c946938d2ae2139277fc58f035e3d1c7a58eff0c961c0c310867710ea39bc9c6928d1e320b5c2724ef99e8e1ec478c4ee58b1e16242c98f011df21ec603387b09a4700fc6914ec3988a0c9c9fb4eab80aa3aac25f8e149d573b84912956a9cdf3d2c0758e689cc741940758e629cdb015470a47a7807e18b40fd4081835a06cc35d80c680ab3b8402a87a709024894040956a903701d4ac047a781021e9c767408181021134ac5881b2b0239ba40dc0751cdd1e9e7b38ee10f4e55fc7b384651dc20154317858f0d3e1c1435f82b31cda139c74780f31e42206c7614e8f836606bc16b807301c139be0798e6e9cdb03cc8324e23803e49b2691c459236607ea040c081001e38f477080551a4655aa3d8c659262502060078e3d009a015477083d9079e197c04082150f6247e495b84b323ce0b747118ed309363b22711c3d5079e08541bd8ee51dde)))) (q (q (ReplayFast.packedGroup 6 0x10943aa9666a88716dc9084ebda94e470ca7295169bf70314b024c47a58a151a5b9c085010e311a0e7c309039e5824ada95bb1bf62dcc14591850d4a0fa4b1641cf860a073c75e8c5f08420a2c1fe81ff072e088c15b91a50e0a09ea75ec31105e60ff4ae28d15164207fc1cb83e906820cfc39381070ffa45c20e7c30526ce0a2cb13936705160ff405483e9039e102c35d82b703fe5904b379442839f02a418293672c560c7c0e786bb05160c141fe9597056e3af40ff9672aceb10141c38430ace759bc62380a3010e3ef2b15c3e905160ff451a8a530b4607fc8c282b701661a94b155671a2e245a4af7c1072bdd59beb378391070e30bab37ca99070a294a55ac08501122ad2b36c5cb08564e2ab35c3e90ed959a63aa8786accf1b6c3c3566595a60e4462f56638ebe3bda8eac6df23a95986950915aac471b04b11565f8f32424ab2ec5c11171596e35886a2acb31cfc360877aab1f0ff4ac7833eacaf07fc15c565582824a82b29c6bb0571594614986a2ac9f1b84351564d88e2130ab25d3352bd219ac16e5649840a0d12374c4290dd20b7433595b8ac8f4be426c56038db6580ab13c3fd2c4e3182b22c121067d02a66ff80a9074a590e1828c5eac830fa418295d929c22c02b1fc5c70db63be2b1ec06900e2067ab1dc193241958e6ad588c0ac6f11c42745635829e11e42a55631a92258be8a981d2a36b52448da81d2abd7172436f95f0815302a4af55623819213aaaf8c0df09d516260f995c68153588c054936705160fa4b1740a98b124d9c18296230151535620595f08153102c1fe83e901520c44a6a81ff0446506c19f818904f15356210828b1602538445d87d72c1e2e349b8d4df29aa561a054c6f105160ff4b13840b05820fa45808c2f0152538421888bb0fae4fdc62a8dfd171a16dc9b84dfd8296557a2c4c5892c620c246fe56339dea3bdc3e85631a6ce1624912562f861256d4add8b73230a1a94b16c5a3016658ae3b79629a33e3c72ab5c79b1de953868ac87cd0b463c743b780b30d4a50228e8c6ed23a1162618f858929c21aecacb54e1a6ce58a436e8429234a1d9c18894e10fa222e4ab556298dba10a48d2828b07fa4cd433595e92c4f07fcb12c6bb056d52168ac87cd07fa168ca3e8f1d0ede0f4ca42562387fa047cb0956218b2e45b2b0fc76b051e0f7aae7c5b72b9d58763608710abe322ac45a91dba74256aa34cc14723b502a62d183fd0532203caf887cd22b23c748b4876f0152188c34c561980d2027ab09c0c503854a8606d92a0ac07171c3c255fd818a0ad29b3c2f31a25220e27580db26cd1e7e2d1876e8d331a643cf88830d5d57c6407880d0ec6069ca3e830b1005569620981d4a67b037499e558183620c4c8b9551f8b460fd43fe81baa98b0364afe508d8246547a6bfc27b00da0a0a5d8c0cf08265692432c5891b5908cea7282328ffb467c8b445899afe3554b0185892b02073a165c5a92c31073e2c48e011aaa35fcb0194c52baa0fa41659613210a10c440691552baa0bcc0758bb114fa073c67642cb8b1238046aa8d7f2c065314aea83e90ec6172c21586db2b721cfc4329613086220343fe82cb06165784aea83e90862203c1fe947d05e62c823fec6db2b7210ac2e581af0ece139433484710ffa1d72760c47109c91ff62fe860b2be10b2e3fe920d211a3b04839813110060d641658cec857b0ff435c820b05795606ac095e0ac333be40e55581ab02571211ac0770469531621286db2c32171c3c39557298a06cc27284eb08ea0382b0dc5571bb958660d785cb2b72555ca62d5e1084a0c443b383fd231a0f7ca62828f2c1a56cab0ac73706851b3608d812300551626b018d7f1aaa380421486dd0b124cd4b0a86ccabcb1b74419c1ad0b8e16a4af284e48d9b0b0437884812c26423484288330d99585e39b8344ac2b0bfc663828b234a19acaf495818d165602b09cd81070e2b4ab08c3d305b91626b018e010b123552b07c1492abd16262c495eaab631a2cad8560d8d0a1c42371c6852b65162618886dd08521d9c1459173234a16242c7805503de4804352957f2a661b8cad95603ac065822b05d53b24192196943886500e63b729c5c86500e64e2ab04c2f306123442b03c5030b294c7e024931eac0b16a426d5603a44a3802b00c3d3078a0f649d34ac7958e04f452255ff87a60f141a055fd81a600aaafdd20d2302058aafcd5e907a60f14afa55f7953235dc09b8bccabeb0d041a1804f041d1f263e48812abe732541c38a66a3a310a48e855c7862600aa6bfcdad1c0235546bf95c72bd557c61ff85a9231a48e68bf92390c2d57be3938346ab671d4cad955ed823600aaaf5c2ff198d576618295d8abd30b74aed82e0abcf19a43ae55e58ece48042ca86690e3e14ec3ae55898b12562426d53a7a31a4e9c1ef55e3881210145e655e185e60bfc63c55df80964a8aaeac4072ba9577603992f2abb701cc40e55d985fe302aa62c6db0b8e1094a628786ab8f36b435d95c6abaf48649469184abab101467651cf8852473aae9c31507bd5746225844d0981573e06781d4ab9b17f42fc875cab97563c1a355c990fe1f8aae3cebd0db61c4434595c49067223441984f6ab7f0ff4adf54a5a83a484275ec3fd0ece10a436e828b234a529415b832f1d7a45cc2c78786ab8b0c141798c1a9aff) (ReplayFast.packedGroup 6 0x5cdc5334ab5956a3ef2533d5f314ce2e7cb4581351f7a412c915d2b5245533265e696ae90671bb44194bcd948a0fdcb2d8429086d2916b95972f19922f345eb8a45070e5cc2664d72f039e3254b95972f039e3324b9bc2ff1b59325664a82ff1ac933262078c9f2be6299c66483e92e6b10c48ab9442ae67073c61d57318f2a424ab97d65b2e5b0fdc937572bad5e464cb2d841b2d5d5ca636f84ea9fc309347f057278b8a11c4b92c0df09cd5c8e2e580df0dda13aab90c291017602c2b64c471188f1704623568bad92299aaecc0df2d155706ae08c9f060636aa61dd5d91876327a5f7c139026a2fbab8fc6c101920b7aa71d4e305bd180e30586030eb95c7662f82fb198d5c6e31b86be98770bec61d57198cd61d72b1cd6390ef15c363be970cae2f07c40f782dcae2b08aca64807105bd574e99e95d2ae2713fc0ae5487a9be105c2db9486ae230cfcb74820eae1f594430b570d859e0dcab85c6e50dd6185ab84cc5d25455c1e30186be850b22dc14297058d82537a142c765081e06a48aa88b72b0e0d4c0648803050a0b820abc15702a600aaae9c2df2a6a08ac0154353882216dca48835303a533163b495d298bb0124025834498173314605830318b9331617d830719892dce7e38fbb04863ee255acab516e6294a350c0af0d4142362d483ff2119220eadc85cb0ece220ab81c68b0e295c063e695148d2b1c6c34a8736adff13fc2ca55f3abe6327ab7ec351030159862e4917f2cc15bee0838180adf31f64b7bc7c7030557b61ff81ad0b524f443b8916b2bd95bd61a196e92de7487c39b56e78b525b9aaf6d5ed2b055bc639381072a1d5bbe2d9874727ee155c27d81390a515bb60d685a922fd514eb749453067d5bae06486c127b146d62db841722aa22dc8da56e9867e18fc1a156e7ac7e0722b6ec07902c5567e188959eabc35784b6e56bfa2aa526a8b9c5b50aae45ca63cd6bf18f15b961a0863b2be905fe3ec87c702fd5b8e13d828300da4762b70d5cf2b42360ab6fc66909c959260909648adbb33dc1758c9eadb701c40ae5679883e59e2b6cc279050619848ec56d7809a4a8aa73c41f0f16539ab2dd65b1a25380e3b287631c05596e175965aadab4a3400792a2ada710ac2e5920d0b961b6cadc920709c95b4606496cf8b8e1b6c27556cda2de45a2b65c41d22b55b260438ca8ad8f172427556c58cd21d62206c40d082a360ab61c5c922cd5b063358758ad7f33245cf95c519895af617b82eb19891ff63fe9598acb7073c6634fdf883a464a7ecc41f2d793f3e7ec8fcf04b23f7a368c6d12cb55af63c5843aacf31e2cb01566facf259bc7de4d7f817235fc01556918cb65a42b5dd18708611f163e28186ad6f1684b5b4147828e4d8ab5cc5a107ce5ade08681ba845f02c4375802b045e0b92b5acfbd01e64212b59c06900da0b6ab57c0a91b595ab60a694c8accb59946d656a187fa0cbcb5055b587fa0824ada56a987fa0824b2056a78cce1bbab18c5c70f0a1e0c37095b2a3f316dc20b831106e65a9419bc73f026258c20e7c1cf066e47e420d8dacad2b02e4058568b8dbe0b7ab37c261048e43ea8fcc1cf066e47e420f8dacac5f4a849b154e187ea45c28fcc1cf1b5a47e41d09694a3f347e419b84192c5e470c20e83cd07fa5a540ff82b7014a1c2c383828329c213a2b17c337079a0ff48fc969503fe0adc13d870b0149575e35d8712aacb530c3518616a9c301a4aeb51f98f2202928b9c4fb23f12b5620b85b72c5e537a19bd66f07fa10f456a96a72d5207bcb45828b07fa048c8b986070cce5abc79382b5066e070a8b9d6a72d665a2a56ad6ad2d4e0e841d196a92d160a2c6ff96b50cd6199c117866125065594064933518be2b540428e1522e52b5652294e115a95ad61fe968b2d4e10f4b59c39507425aa414595e92d565ac636f8790ad5f046cac085872b055ab68e3968aa2e7385c7e3917304aa0cbc7dc556587fa5a64ab254e1882e561c3eb94e116e95aae37693350cd657a2b54c3fd087a5a2c8d286df2d1646943768790a2a7105c8a954e187ea5382ab2d56501355a9e8cb968aad4b0c441b856a38e360d1ab45c1cf2d1636b2b38c3f52ce15a8615583dead3f1724b4ed20d00e2456a091c3fd024602fc0e1569b81365a6402181c2ad175a2c689568d915622dc9fb568bad160e84b4656998082026ab4bd2a103b13886710825f1c615a56b468d12ad271cdc1a056918cba1e1ab47d219251a0aeab46c2f118bd5a162389684ad17073c1fe84371b595a26020809cad0f1cdc1a356858b821392b41c0692cfa026ab40c65d0eb159fe034809f2cfb0044070400d8a1a0032b3dc5b5082e4fdc09e962eab8b104cae25679acf209341258fc6acf341ec1318fbaacef19743ae85fd0d1d43ae87e8fe104ae43aab2ac5c9241a59548ad567387fa0824091833eacdf073c6d6564380d6058aa42c3f52909590602082b48ef71cfc3bd562d80e248628a9c28b05b6469406486c122a6561ab15c2e105b6199cb13c06d103958160438d22a5130a0c13d806d25114ef603693bcab8b1b14ae79153a2a6537a0e7c42f039d1dd63608774ab7716cca5a51d585164752abfc6b92afd073e9b3828b2c86073c0629184a3ab109c8ea55b5817e0ad28bec55722f90d6609a8358ab2f0314b2b45639b8e158c6ee54a78b82)) (q (ReplayFast.packedGroup 6 0x1ae438886850c665e54bccd0791f8a426483390b7048e126c69145fb8db6171c034955700550b2e0d683ff0ece109418883df0db6171c3c3874d231a17ec3e882ca9dcb0c441ff811f07325ba214bd08d0db6171c21287870e9a0ffc3b381ad231a0c441ef85fb02360a5caab95d2852f1b6c2e384250f0e1d340d683ff0ece0c441ef918d211a17ec08d80af052e1834772802aaf2b5e44bca45fb86220ffcb748365072e5a1c2ff85fb2b86574c08285852b055a1e1079686949f414484c90c5245e42a42438a4eaf2f16c4204951caf2b2b2c2ac8ab8add30d0c38d9615add25852bc9c83d0af55e462ad85611ba95e3e17f82f3060a300abc6c565010e13c4255578b85e65e2617f8c7caf0f156c6d3576587fe5d8e3b3842b2a8557dea2992f125691e7e1fa87cd22b23c743cf80b32ec546668cc876ea73f40ec10681c299ef0f7c1ad82da881b5d9420691c519ee0fec9cf4ac7958e57da1acc40f06b15b6e31f8738a3eb47d41b34e23aed6388c30b567d80d259f404e5073a0e60d548254befaefe5b6a563cbef158d5e1605f811d03850da61d59092863b0da418e5783831e4832b21cc9f2c855e06022809aaeff008400d80e09c47388c01280e0aefb1384260577b84f609e404c868c863b03fc18e5779874a08140498278863b1c8418e577781ba0b7a579c1a703522bcab70c5a9023a5b82350c1430d415dd609e8110ac171714b0556138802584aaf9c3f9083657cabb9c38b1b595dc603b91d6881b1034bb25747ab8a2fda206d1470819573e20a95ce9817042cba3440d881a302ab22c4212c895dbe086904682ff10442db813502fe074a206c40d061237e2b70c0c1038957060ad955ea4770fa43b74c7989fa16520a3d2a1028e00aa3ffc6692475103663c840d1b591d3e3a7854e86b31f643ff8358881b5d941fd94710819380e9b888aa9b07103c20b8d82881b380cbb2939d07f65af4054840d014a0e9c6898ad31aaa57045fb81a92dc21f5c6c0830d2ede1aec663576f850e0fac3dc55c1814a5704663871704e6031415c55c185d6344aad1c6bb2b450d66186838306b111761f7845c98f35d94ae08c791b590cde2108223082e16dca0d833706e531e663c94971a2337e417b8d1298f35d941fd94711a2231e2b9cd1a90d3e5ce2ae0d1472b824e761fd939caa8717240d6918d0b521dc48c0966086af0c3420293a12a860d5abafc2012ebd5826111839f1e9536ae3d287d699ef58246d58cf6aedb080c13d576b8046007407057698efa56bcad95767883e5cc2bb2cb751bfe02a4bb08d54aec71a9415c5761ae8a3772bafc0c305695d7639184ff06395cbe6d6972f1b015cd620b9734aeb70c641b95759844610848a957578b0613aabaac22308424692b1cc40b2c715d4e28087249ff3401c07890849f5f3fe407880f31f5d407e2d19742979b2f346c04ff9a03e03b47fc57519f9a03cc861574f8ed20c6c1ef5371a2aa22dc9b8570f83da207c01583df06365c2cb87432b8e5e167c087832aae9b1e44a4b432987060ca2a5ec41929795d2e0598f18ae9311c42635747821e2d7aba2d453233e52faba1c38d2d76469aba0c20101260a0ab9fc7a52b555cf60f681ef04f536aeb0482f71b555cee10080c305715ce62fc86eea32b10748ca573782720442b99c41d2e630fe421e572f86fe3552b95c755266946be3458716836f46bc0db5669884a59a2b5ec419073610e2688c3032d7a3442977c65f0c2d345e024925525dd10362068ced0822345ab8ec22323215c361118f5305be0f4cb8654ff8842088c1cd971d0fb622fca4894df0e7e1b04a7f571d8736105c2db89c303a60324098927fa4fe3d4ab08c1d10262541ca0d877d2c215bde16e839f24ff0f4ca0d5171adee1f3a3d2c3f522e11a8618b941a85a30b44350411188221d1c93f93f68213042408887a4ae2b1e2c7a3565b8c76596ab57c22b05b55a2e31a8210accb45544e1565b808a0842b22d155116e46d41e99370abe70a2c8ce88bb0fae4dc2acec6a509b145c63e6915922e20c948b455878dbe1c4aa29c3ed0b42044c0dd54118b46044ca6653e3901e4e862028430a33b0fd42d187cd22b246729b8c41726e14ad6207959ca33b3c748ce876ea5371f340dd51f980a64f8a6d7c6310e71332620d8438993f004c00d809a992b012ca084c3b8096012419f4bcd8e8e37b25cfc00f024d2ad60128017018d299e1029644948b16dc20b81d2938b105c9d049c3882e561a054d65b238e02a206cc42701b121961ff8bcc81b35a6c06c806b03b1073eb888045067d02a66ff8c9514ce325452281cf01520e5c61d40a9992a596c522842106220c7c05489c30ee61b7443289c50446506c1b982dd2e2e5c543aa83c50526057c94d80292dd256ca4e2c0a32cca2ad24e1cc95148a073c4e189c5173e0bfc5eb49c5acb6108411191f91c01270e64a973281533254b2d8a4508420c4405489c513862f5c64f86dd2e66088ca0d837305ba050c3a68753078a0a4cae9861702425ba264fc0a92cb6108418881cf1b5e327c5a683ff179a088c8fc4c9f815236bc0e78c9f2cb610841889599236a1f2a64ad14d14892f3608f945329b9299e0e795c0948b29140e78a668ac7158c5694a67ae6e331a522ca450742073cb8e4a4599922f345228773039e0c7c4328c95039e) (q (ReplayFast.packedGroup 6 0xcc42c383df231a02bc36655bd80963f52550c5b12aba175420b840f10ba35f4b5f8aa0ab533f44aaa5287a50e151211cc66b250e08e2807c1ed201d07462d887af03a1564e352871091071b6c0d78882aa3725d41758958a8ff0bfc179894ea8c30c442128370a8074be427253a38c7651829cac31328054d0e2d8951b03a1441e07380eb1f8508ce0398232a1f70bfc60740118022003c07050f79a1e0bcc6d350ed8b8e56e42159207241943a6b238710a1cb166c2ce859916c940a61a3921f2d0d405685b9079218a40a496a909893b7276c2af89eca01f07bc13c42338b8e08cc9d584250f0d40361fe947ea0130f9c1f48b7c9ff7432483c9067215208f49e24ff997b65e745c74fe3884a1d34bad4fd5af32431c15190669fa30f9c1f283e9162d3f3e09e8ce4832b06540c793a29f5b01bc5c9c045013d2e1e3ea81d2800b1b6c2e3800509d52cee2d8951b03a5219ead987868eff0114b0c4333866656f238fc76706224e5238dd5cd23811b8e647952716751ae635c871b0dc6090c12d8fce8e371ae4131824d1f9d1b8e7e8824f21c91ae635c86e3047e095c7e746e3a1f609047f146b9a1da43a41258fd48677048408c92a0852f0a5c19d824304b63f7219dcfd3049e439a14bd0f71ff60904883429594ae15946254081af222b2c2a98ac0800b171c36d95570ece139403a871b000a0ff49e186bb2432197cb4782bb056e10a4abf80d701865c3a002c78b0e361b6c2e384e500ea0324aab86f1052e08ec00295a9052a1c4435886b72bf248043c3963f01c20f2c008846309ae16142cb833b08f6388c39280810aa21ae2368cb932f59020611d91c30a922fbc1d2827b067a5f34078900f202a402480890052032219c040433b80ea038400884630b9a11fc2b8864506765e2cbcf433ba18a42648079361216d0a5636d85c709ca01d4aab870b0d0e0a54afc92012c7e0384008938a852b1b6c3689651052a0382002c2970f161c6c36d85c709ca5a14239960d0d161c44358833b24021e1cb1f977f1c460f2c212800509623c52002d1c30476135c002858504f60a043928099096a1fa4bdd433b8d4a01542e384e508e65a1424085cd2aae1d9c3bf93432f82184c18a871f0e9a1ffc76184d306761b8c5c38f15096a099cbe38ff901e2403c804900328ca405a78acf15201a03b47e14f1581e203cc7d64b87874a09ac2ba84c88dc7120416e83c5000a0d0c14097bf28ce12d437197912f3621c617f8a6a8dc7414486290c920f2018c4384005890208ec18f85cd074a15d426482712f8e03c48079015201240448019005000a020219dc4810476570c78a95e70dc609ec140833b013212d4bdd46e38b9a0e9419985752f951ae65c397c52f590a5e3c582970e361b6c2e384e52aae1ae437187110d621adcac995f980ea1dfc33497c10e9611faad4c6db0b8e529c212847f0ea61e1a371c6db0b8e139403a870b115e197c34892f9294e18d431884d92daa4a8c21495e900920f4c1e283468d731e2c14b871b0db6171cb0686e30e161ac435c9593a4024afa35cc6a500aa171c27284732d0a0324aab877f26865f0430983150e9a1ffc2cb92bf2bd257e41e283af2f7e0d1cac985510d711b8e36d85c709ca11ccb4297c92daa4a8c21493350dc657a402580490eba0f4c1e296a28e371b6c2e384e5085656e438d854324194e2e385868708c6136238dc6db0b8e1394adc8669085606bc03a95570f161d9c23f960d27160ff49e186bb231a1a2cbe4976901861d74af392a1062a1c6c1548f21068e04641d7538b8db6171c27280752b7219a423f960d01be10ac0d79557052e1e2c3b385cd2b524e2c301875d0c261c7c3ff97090e163b0c26992bf2f9e15d48ba963b05015f3e11d84c90132025c94a97bbaf765f3685e90b920ee42dc84b903f0ca646eabe5d7c72f7703c4807978b2f355c26388868b257d30a66148da6ab535834adc866908561d34ad49708ac1b1adcb06570986221cdcb8497c90d625524bdd8027002a07bc7a58126af931c4426c868b25f15f1e85e90b9201a4fac83257c5af2e5f0e17f8ba2af83185cb8b8e22af7f0464090933caf7b206c99857bb8c2e1cdc0f68344af7315842b28dc0af6f052c2b68546af6b01c403996a48dc71b6c21297170b8e1e1caab87112ca21b8abd9c0cf12e95e3e1758cf4a57f5e3c95f55e78f0e3314af357b187fe06b4ae3d18d2b8e0f7abd7c1a5033a14dc2b857ad972e0bac5d552bfa57e0bc41758c04a57f31c417d8c14859730ec62e92bf0c6e0b2abd5c6050bf21cdab49c1ed03e65a4abd4c6bb1bf55e9e524856117d12e1e5c3955caf4b2fcc2a98be8aafb07fcabe4b87af2e104c2078ce4970b2e1c179830517092e1e5d582f1170d5a4e30986012d252e4e17f82f317255d962d884092dcf175c3ea81d4852f0a5cbb283ff2bca5b9abd1cb8705f62e5abd0c24928b55e7e6cf855f1b295e761c28bceaf372ab4a8ec5611b3d31ce639856514b53b96a0e81d49873104caae4c298aa6367a35ccee50d725e5c5c1c2ff17051ae66148c390d722e1a772c2fb060a323c64e8b970d7316d4207951c852f0a5cb6742cb8c621c4214bc1ad07fe1d9c212831107be02bc36d85c70f0e3b9484687530e9a4634a5397650596046c2fd82970fa2587c71191f504160a642e685751c46) (ReplayFast.packedGroup 6 0x388c1548cc4852f43941fe8b110b9a131c35c85510aea1da427e854f0e7e1a545d4900d249a3c54154833281b70e841ca83a307fa2c4418f85cd01b648345c18579182238849178295052d30460148ffb02c52e0e06a81af098e131435c8575089611843b4815518212c460f68b8285a30b4405784e30dbe1c24383960d07ee453421b93bf07960f3c20e8281252a0cc42d493df068218f4b7946b9898a112c22f861685a32c4405782d10da61b5c27086df0e121c1c378960d07ee0e8c219839507424efcac48cc51c461ae494ad6d51e291ae62e6833127be117c2bc86b89623036c06a81af015e0b4427087090e0e1bc42e6960d07ee0e8c2198395074233149df940f252a15e458886b98d461ae294ac4c50896118422f92950b125a1aa07c5a9066254cc9ef9029245e25229cac40b11452ea65d48b90a71711348ecc58d09c943a6b9687948d475e5414a86a3245d3f7625393ea9c43082c7104f7d810e0612710c3fd01aa06bc0f68209065e0ce4a9d92a12c3e1d6cb234685835e567a264ce2104ba098479f40af815e0ff4264960d1fba3df406e86849fbb4f0c35d85c901aa036c20e920d2aae13948a78fdd018643a2342d3c30d760044b47868500ea4a027fdc44f0c22181c3ac85449efb02bcb06914d099217347fd9197083646941d183a1262e15e43518f7ca0531b340e34ffba51a3c527eec8af0cbe54ec30086909fab1ebc4e14ebd809a118a639c3e703792e0e0f882b696375e8c1828b82962350f419895df09b11ae618f90b71f8a431476d9079094e0ccc12786b8949f1a9402a44df89fe4e52165c2cb16220bcc58542cb85fe0bac58d40af815e132400285cd0f2a137c1d183f705963c524edc66d2a91181620b955c89bf0e8c8b6811f2f5e4a0214bc297216e13c435c40af815e132400285cd09be1e541fb914d229e0f2c20e841b00225dfc4ed82cb024e4e2cb0a82810c0a01cc8ec49db802246dc2d4928d0d0a01cc14044df815e00142e684df0f2a0fdc21b83cb083a106c008977f2bcd137e05785cd099215e400283ff211a16a434281c90e22213c2688795229a10dc20e841b1df22fbca7285c109be5e5452742cb85964a8a33fc6310c6a0d02057c5cd000a19fc05746a38b8201ccaee8ebd0a8a152c06f9712815f3f542e084e5015e3f54b06839508660fdc264847b262e17342bc86a3052a3c549518049009648bc960834707a657a417882fb18e502be7ea85c109ca583421980af015a3f5403a85c12aae173426485790d46276c36693ce9fab13247bed7951baf17342bc86a3a16e03cc7e246858e164da426a44c9800a1734264868b0d4607fc3424da18b3616646d04c138e8e369a550cb670ac228ea51eca3d154a156c6cc4a3d8ac2154c553480b90162b0c2ad8dd6901715842a98acc8d7343147e290c720f2419c30d95750062503a358c80b10251a8e264868b0e221a8c26284d11e291a8e264868b0e221a9402a844d08e658341fb83a1201e0a0435895490d46331416695c28d47106420d91c28d0b0a0c33fc3a10f29132635c93c32c1a1ae41fe84c925020324002870b0cfe1a1460990e5229a576c9a68f7d07960f34219841b0d460adcb478e2300e21394b4284d50b161d6c25c872503460cf4040873d83461cf47e28aa120f2091c51e4f7d8b9a4534aed83fd2502120421b919309b61394b42858d0b1e15d404095bf05523fea610c5d510ba217c8aa87cd138606e457b4c138e1637ec35c4c1187fa036c20e92752b8d2e466108c3917212ea62d78f7d291210542088ba88d73132400285cd1826304426284c727be1544872879507ee3f548a696850aea0e8c8c983cb08365b94a7286b89fab1c44608cc1118264a8c26492810e16136a609c4c9250217347ea84c722da304a7eacc1109924a0424080050b9a19fc928916d2d0a15d404095f9229a576c7fd4c6d9bee154c6f34c118992304423084c49823173400284c9002a003c00b84810e1619fc3428c112ca2185c18a879507ee106c63684b9009a01440298e3d068e0cfc662871d23820e8c16692b101023fea636c5cd000a132460887950836130c8c98c13ad0a15d2608d34d00211ae639386b9182616bc2ea885f22b22c14a9391691821304e5848c6d0ffa304a40dc0050f2913362d78f7c8993132426f960d2326107420d8ef91e2913267ee847108e6137c22685cd2c1a0fdc8a692cd262e206ca9e8fd50e16132431c84cd2b7a4f0c1079029024e03f401397bd0ed255227ead14d262e206c1fb8075089a1c4497c8fd5086e0f2c20e841b2efe5a3caf3c1272e213f5604083f70866135426c8587015a4a8c7ea95c6ab7b0c4caf3553d8b9a4b34ade870b2a7956f6b06914d08e24c5c04085cd259a1c4497c95bd09b1591eba98616ac1b0014afcc5cd0f29579e1eb83152c0d3f7603a80050b9a0ffc7ee811f03861e548c9841d08364a327eec5cd259a3f72873c3ff0b120d0c1a081ed0d993f761ff8fdd0e22132426684d103913f7684683ff08e201d400285cd0e164be404087952bf23f749f09197086e02b420e80e09fbb453498b81ad00ea10ccaf391a503ba47b4ac185872b7e3f561548fd49fa7439c7ee823d1fa5439e129824721cd57e697c914d262e02049288fd4abcf10cc05743318b521352057c3ff035a01d422681c30392))))) (q (q (q (ReplayFast.packedGroup 6 0x3aa273dc64d282a4b247a2917524d63cda236c23b04ce09c44508877237a11b4322864d1cfa5102236c23b2f8e45843b487671cf646b49a79345069646ec23686690a87150c3b0446da46208ec8b092d3268a0d2c3b4876708da1d84331926b1ed911b628b846d1da146ee11d97c722c24b4c13891bb1cce3d04270938d1e6d46ee11d97c722c24b4c91892711cfe3e94270926b1ee146b61338ebe9cfb099c22680450ed61da40f693890c2e3c6c31f82071e5e3114be48e869cf708ec13a826704e25f1c4508877237a45843b5876907ba16342c3876703da000473d91ad089a19a48ba8543240e1ffc9c487610c7e0d2c73e8f251e364b447974e7da69e086c16391bb1ce639ac9688e7ca3775df477351ad84ce46b273dc2671cf646b676880671d7d39ee13382711cf63afc762834f1de139ee133823b2f8e45848dd97cb2f9a4d3c1638e7b0cca4e248d68e6aaf9b39941648f2d0cca4e248d68f1aaf9708ec10d8e6501d63c8a8ddc26704765f1c8b091bb04363afa8ddc2671d7e08ec1338271058e0f5c1e88373114a1644be584b1256213847378f911eb246ec74a57cb84ce09c41eb83d106e635aa452c4b50a6e064445257c983124a3abe3c87504e2099c13a823b11423b7a9c4c76b0ed207b422586410c2d4b963118e918a121152673c2c509c239da539cf29069e0f6c1e8866505ba3e641638ce708ee026425a8ceb14e63e3428f817b1d5e39bc74851fd889a3ca479f876b07b61da41ee858d07a2161c1eb81ed0c8212c43ff86171f3a0dcc332834f05ba3e641638ce691431dac3b481ed114211348fe86410c2e1994be251fda3fa3c5c79a864d258f5f1c9a451fd889a1dac3b481ed258e185c3228665271247f47ac52c78c7618fc972864d1e563cbc37f92c6a5cb21cc9a38fa091435f14450944125ca0b04be487b11e924d243818f60a5cb4b9479b8f350c3e508479d54418c96193478f52e58ed61d9c972866328821bba972d7c925ca3d747b8861f28423e12972c34f28aa187c9728f48af933c7cbce8f1a91431dac3b481ed0896190430b86450cc622842f587031e45228645097c90bd61c0c7c292f51ec15f262f597c78e063cea450d7c700ce228479e8f45259655cc7a148a1a68e5f247bb8f950e062282be4d2cb1f4e22843818f80af8f3d949a392cb1edd5f168fe94491efd5f0630f861d1eb55ef6036826b013d5eee124806704395ebe15181faaf5b017c12482c504395e8e036804504ce027abcec61f090e4a9abccc3fb03855e2e32d866704f911be032852308dd5da6241862508d6000422c421d8c9a087282ecb7304b6093c82e575ba6a2483c9d05171821a45c4b5b57538b4a4ab2ba7c6c511455c4e27a80cf2e255cde1f986a91c755c4e2d8859b2dcd5c462d88e3a90cf1084433570f8f9a456441e812f22d14c3608694e123725632896c5bf083a4832893c13524220e0cb7c4c9586723252875c06b00864c327ebd0eb049608fc7eb5117a24e44ac88b84972259449eb879127090644e2b87c46509165c3a934c0690139220632c926890b700e4440885aae1f447c242912aab1b154c90451b387820f0c90388b906e12b465c3958c909b2afc568855f156d159e426856685a316bc1684b9f80362e7a52aca55189108868d9822094ab021c52a560b883a582ab84c135081e2ceaae5c3fd03fe572aacec0b32b395bd6a7092f103a55bce8d392f123cd5b961869736ad7f107c3c856a387f24ed2b43c6810e214816a6f92050af5532ea5f872f299559461f681ba83af105c0eb5649882a133244dc89b0e9156c61cf95b0a5ab092496a516b835a45aa350c39f0d41591e1d29648aa7f0fb4a9f431b86365d4a372c6e52ca158361ec80550d4a0f1c15d55f9806241929d2d54127491fae03387eaa0b3105c82c4f27ae2e3c9aa88c5c12a2154662db9518985b04c461653bb80e24eea2f6c6470bd922b622188ac9c77166c71d458987fe1b342c48346abcf4b3426285789547579c6c785611545579e2b2855f154933962088ce4a49b0f9c92655c783625d3aae1c5af17fd569670b82611dbd567e2c384d49873567c4c58c39127d567e14b8417082a243a14bc5af052e1752ab2c537172133c62058407080a33c24edc44d03de276aa9ec34128760cfaa07c3f30ed94f860108126a63f166c2ce8906a52b35ac3a38dc4a49b5aec0de44df8232137a75ec6331d7948ce2d785b10b5a2fd28a8c0cf1871441e20491e6a01b1f3478e80b307fa0aec1e9947c9f6351f478e83d322a13dd620492329c43033cad24dd7a01e1a42610c58d09d5304638484e8975317042a3458b8b1613b25c8c07908fd2e1e00c800f018d2e0e5c385d68e7b19b430b471d8b621f2c3e6915510be1a8e0ea80eb0bad02be0578695a20e3ec4079902689c7185c147956485a33dd42eb4297a946217214ac3cb07820d0206dc5951da603cc70a40af85a20ff405784e30da61b5c27086df0e121c1c06480050de258346fd90e501b63b84879966f229a10dc9f083cb079a0f3c20e80b3056e5dfcb47820b00e2388c14a819d0346041c2a88b910b5e308214acee107fa4c7c1a196e92dea1c74267854f098a15dcbca873c81b737ec1fe84e309c203242e683a308660e541d093bf01b65dfc0088bef024e0a5c2bc8dd70d460a54105924d1e2a) (ReplayFast.packedGroup 6 0x26ac71b4e6b9c56128c71647618e0638aa341c6690a6a1d5a2f6c5230bda1a0c24a805924791a0e2f6916110ea1fb48de85230c9a05f411d87691cd61a0c9c48e7d0ec2129ca244e6b935639aa73ece7d094e515a73ecf610cca496c7bf4e6baf8239ac25384a11e9939ae32686771cfa1c0c7a645ed80b2148c11d85ed094e12545c4d34f25a63dfc7b084e11ce117b60be87690d06148c2f68b891d62016411d85230bda21d4969934f1eb239ac270938d1e913ac629185ed17123abe43b91bd1cfb00cc73a4b89af8208eca2a49ab8ed21a0a2f6c05904764b4c2f680f31efd17b62919389047605f43b4866301da2e242f689ab2ae639f47578ed92db6396a757c7692db63e8273ec3391f42134472d45ed8a46016497e85ec971303cc7c245eda71219942f649ab8dfe55d2341c3392db5148e0be82731dbd11be0798f7888731da43b387570eb2145c1a58e7c82fb3abc76f8b891d8a11bc1e4858d07a20f5c2c881ed0c6a3acc0be86810cba1a0c32d83730a4626ac2a28d03087220847588ab91ad60e1c6ca4eb18ed20f241eb818d2c2926ae68187671ad637346e287471f552086a818d948a470f5c1e8837303da18d475988210a463dc2410c48f1a063e220bec1ed0c6a3acc5c48ec508de11b43b587692712185c0be85ed81e63d820bec5ed091205f441083d707a20dcc75889ab1a063cca410c23b1e62277c3458821278a3e920bec5ed091208ec3b487670eae1d6428b853902a20d2c73e8f2502fa239273ed31b110117b611d87690ece3c6c32c8e7d1eba1d5c3ac85170a720d2c2f692ed25ba55a273eceb51e352e267578ec508de11b40f68e310c6a39f49c48b889cfb387c1ed83d107ae197432d83731c720b7473e8e3497133acc7138e1f0ed61da43b386171d6e38e45c485ed0a721d5a5c4c65900ce08ec3b487670eae2e243ac4eb79c3e3ad61e883d70e7e0d3c1b989b69d671dac3b4844d25dd3abe236866f05013a962708e349d47125402d92fc8f3b1e749a349ab8d16277a410c76b0ece1bbc16087b08de748c49a045438c361bca237c3d707a20dc4236823b07b616342c882810a86208432286810cb6197c16e854f08de3d147988eb71f4a0d3473d446f9f6a0f441eb8371135611bc291c3db07a20b7478f8e7d1ed911be1ed83d105ba1d9c2378ea31e5a0d442918cef1afa1b146bc446fa4e20d3c3f8882708de39ec75949ab87b60f4416e83d706e23c5c7528f371e820d542918eae904307b41eb83d106e211b414086350a861dac3b493890c2e0a0422683d707a20dc44d588211d6a3cfc71c8f7109123d7279fc9b7069e0d547524eb59c3e3c7c2448f1a935711341eb83d106e208ec240868b1356340c7998fab1d630d3c4db4d0387920f443b389d9886e1e4a4d5cf171d4a3cdc42c8f44904316342c8844d0a9e0f5c1e883710ece26ac4ec89e30e8e3d14798834d1d6d17b62f68e2d1eca12247a845ed8bda38942498f488bdb121424f8e268a871da43b3968088db08ec3b483d10ece0f5c133827108da150c2f683711a065b144104ea980be486a410c82107ae0f441b8858d0ece16442a3875a9ccf3cf42488f36904312048ba943d07ae0f441b88821090e3a9c78d8f35069a3c6c1ed876907a21d9c8cd82dd1cf63d62410d44107ae0f441b88f371e3e3aa47a488210c3e458443a86750ed21be47b9927d1ed9340e2a1846d0902399c13382710bda11b4240858d0b2201bc6818549265e0f6c1e882dd0b1a16442a483d706e23b6c7628ef11d423afc773834f0a3e3abe1638cea9d5b3b6c2518ed49a0717b42a1846d04e2099c11d8ed51d8a3bc47508ebf09321c0c32488211d96458496588751dda187433a45ed88da1204138826707a20f5c0358d03240e0dcc2f68537114a4cbc61045ed88da150c2f687ef8fde12742518f4c8fdf3d4424c8f768bdb099c138846d0902340c903854304764e2432286651d5a3c9479e8f951f220d3c37c82c704361fbc8b0888710ea17b2756c2671a064e24332846d090209c4903854309460f6c1e882dd07ae0dcc7c28f231e763dfc73ec34f1cf70b1c6774d0388da340c2a14e67a87a339a681ca7319cf339c24684991e91339e7b084871e9929ce240943c914312347bb47ff8ffe121c2488f508fff3d9424e8f488ec318747c0454384ea3b7a236c27104ce09d411d83d107ae5f1c8b0846d1e7e3ca43b08eaf0ffe3da42a19175096a3e741b98a732ac91ffe23682752f8e099c9c68f288a8711b413a823b2f8e45841388f3f04ce3ca43b08eaf0ed21d9c3ff8e77058a017c0d5821924e219141a585431f391ffe13a826704e211b48fe844d04765f1c8b08f3f1e521dac1ed83dd0b1a0f442c381ed09c20b747cc8653058e086c450834f0ffe3e72450cf991eaa3e3431d863f1f2e3e6c28486f50e22340a3b0c06310ae0d349698f690432339c7cc446daf8e48c48b0827104ce08ec1e883d7114221dc8de846d06e246b4326934f1cf61d84031941525a6399c7a08f3d2676138479b47618ed216343b385911d4a39747568e7d1d6e3ac4754854700ce1d8496986631d653ac63b583dd0b1a161c0f6844d0cd21ffc9c4863b0c7e3a9c75892e51d6939f6756834f25ea46ea73dd34f0c9a39ec7528e5d1cfa3adc1a792ed2377086c75482c709c23aca73ed17524d6)) (q (ReplayFast.packedGroup 6 0x120c854465180523ccc78f844d08963c9437887090e16194424d8483215a3f04857862504ee09d4841867b007e0a8c75a81fa8ca308ec799844d0896425484f909d091e194434b8fbf04de41d403382c7111e4b4a799c44d08963ccc84a848d21353cce241849921553c9675b80289e3f113422590a5090642d278bc10d20813ade2408eb18c0e17fc3464e4f9c9e11342258eb09d6b57249854eb19d623f9c2458fe89d63125c2428fec9c9f127c7274e919d225382757c31107fa52da731c5b50812074a0f5c1e903d61ee230ac4132e2500a630a8a090052398c753ced31daa3a648614e639d4e00a473190b68c2b3a9c01486150af6398e73189f08c2b112c30a4ea780523a8a752c10729c13a8e2259096805300a44ef4e998bbe17748bf45fb8f9e20e428940298bf600a273ec3f7087900a642f8e7d005215442d1844d141217542d885af126a28849a686db1d3127ee4fd85d4805339f40144e93881610c2014c029141139f62d28e7c8bf7112c2fd4029889600a4749861590be17ee3e691591e3a5674a1140298896113426185ab0b6216bc4fd8e991d4618542268029002e00942fd84e69d47551c2268ffb02b624fa74cc4f5141d27ee2d785ad0b56113450284e50db613d44fd4e939d2627c4ac68a009d27168c2ea844b089a130c2ff86111cfa160caa3873713e2112c2b088e5031221ca748d19f28453a2e36d84e49d0f1f348ac94e10a1e45a273fc727020e547a73ec44b2a66135c35280b31ccb58a4a114e638a12142ca8f4e4f889a112c25284932225388e9a68e2286bf0d7c9a94e4580da4caa64fc6210ced29ce83382531f89224e1f986a90b361dba30dc61b218a42dc24690a88a3b1ab45c7451b8a36413428f90b28a37147428d905490e721cc81e8509208521ce286850b21411bf631381fa8d5b19c45fc461b8c3642e424890a68c37128c24590aa88df188412a942083f70a8c12881fa82fb05f476a426987ea4624a11417d88de21cc320844b0ed61da42a68a7310e61904237854d23b221cc320846f247e186c134817d27be1ab47c78f250d761c0c1248c648d5b1634439864108de153491f85912712198c2a2861b04d205f49ef83d10ece0f5c35688930dfa1a0c1b987031142319462c8c3318d61aec3a390da8d5b1634439864108de153491f85912712198c2a2861b02fa112c3b481ed2b0a1ab2449c58d10e61904237854d247e16442a2861b04d205f49ef87690a1a1cdc44946fd9d1a3a4c74c86fd1d0d224e7b78fa11f4e3cbc37ec6bb0e06146c1248c568d5b1c0c6268dd30492224c78f461b88de21cc72284bd1dbd11be079817d04d238cc42780f11c190cee2e6879084d321cc9c486450c8211bc0be858d03da1a940798269067638c437e861b0d5a389c27286671c3e09249f746ad9c620f6c1e8846d0cca387c3888e3505ba0924356433b82fa21cc9ef86a507b60f2415d8e4f193e21cc9c4817d23f2014c225858d07ae16440f684e70dd601a405680e1013647ac19d8699020939767328e5d06aa39fa727d1d9193f05f443984b11f5909a6439938904d2327a722d43d10e538e62c692449c5b01bc25a917501424b0c0cd83749c4b066c0504e13a5ca46f443b935e9c2301ac7224e0f84923afa030c0612681327e32d91d897271c248ec4a73a4c647624d5c87710ea46f4918976891433afc1268ec49127146c798466b82ea4f720bbc05b005e05dc04543638ed21d9c33583630eb1220664f812a8d07013ca1a446f890250f4341846f1da221f670b84891d9521ce0be858709ae213c26a47f38d76136a3dfd24b1c5612547b046838d0601a42c6846f09cd1e762c684ec8ec3161c26b4683890205f45c945ed9eca22847c6446f8bda3b2c23786830e7b19042a646ad858e3072237c6ad04d211ba356c4a70bda1204a1e8f4c8d0717b45398e248bdb17b424c84a1090238ac0be8fac83cf1fcc0f345f7821217da2f6cedf04d307b431a8eb282fb1a0c134817d03da11b431d959e84d309a40be81ed0bd91a0e1348ed08bdb1904768846d8ed61da4226873c88d721f4ac586ac84d311b470b846b02fa09a476f446b82fa08ec3b58769092a11ac225864124c63a8cbe2446b892a192c0be8265047611ac79a8eaf258d11ae02d823b25ae17b47ad846b02d205dc0b88e8b23ca3a9a235c5ed1eb61254325805b047611ac41488270f6e21ec04580ed10e600bc7278f571d160cf476c45ed84761254325805b0f39148e3b487670cd61d5a23bc7690ece1a0a1b2c8770bd505f675f823b08da148c32685ed02fa1d8443a9161269e383c3df834b246221dc4d58e370c3a0d9471688811c4e11dc2518e2a88ef38dc71691bd08ee4e247488e2488ef0d2c4498e3907b60f4433282dd1c6a398c163847719fd224e3b487672d8922063b3806709224b8c44093051c710d96291846d0bda05f411d864d0ec221d48b0934f1c1e1efc918887711260d9471c92c91c2639f47138067282e389c0388193135638dc38c861d06960f242c3876723da38440e38ea511021d1c56f8b7f0216043439a4ea5a49638aa73ec53709c2398e1ed83d10ece0b7471a82c71a3a1d1c68747bf84364bb41638ea51c4d0d96731834b06ca1efc7094e638ed21d9c731919b1c4e4fd471a47618bda11b40be85230c9a08ec3b086750c3a) (q (ReplayFast.packedGroup 6 0xfcc3b79685269a13a445589130192599200bc96d0052113422593c100521134940844b09aa1a9427480c909ca171c9a681fb2d0a160c33e8a09003e005c01280c701c20fec20d8a0f121a1544302893b0b360fcc42389fa8c0b15444bc897311de1814474497994062814302c59b0c0925ce09b85512686243e2cd8a1a8b071bc448785832dda43c22c1c6f10c1a17fc22585830d7e1352490ce2309d107ee4ef867d141213c40fd892092e31ea43b7495b87f64ed24a8c5af2a4d216e312885a927f23942b089f0921f00a49c5490daba21c2c21e490982fa0a8c832488f87b6448233ec0290cf90b662cf84fb021e532a014c0291412169416c888f0e0e4ab2483c709087924161ce919691e3160c2a746f387ee3fba260d4792e610ece7b9953e8053130416c86f1089a112c01490ad0b520cc426b8707223e44ac89d90af0c96187c32890650de6213a014c4c105b23a2c360844b221a16bc482859d0052228c2eb83b3082e104442f88f113761f340de81bb0166135c2c1916713e923de1518d228de708ec9a493c910ea000437946518c3e00fc12a93c88983112c26083312105130632882d90e0a1aec3528e8b0d82113422588f7144e166c27889e309821b7c2a8893f187123de16c88f7117e1f6c483893b2b9e1b7c4c4490791ee22fc3ed88bb22b20b642cd876f07e62434ae786df12a123de2d782d90d82537c3bc84150dbe243a47ad19929bd194616c86a50d76194447a8707273a241c47b897105fe274a47bc59b11ee1dba483c2d90d4a1aec32888f50e0e4e7474588ab116e241c4b989d505d257ac4c5490785b21b042d787790816105436f897891ef0fa41f9895a91eb0b6474586c11212241c47a85af0b360fcc36f876f11ee22ac20a94a28ca30b6438286bb0ca20b647458a2712e216bc226844b09e2278426085512a4d0b6616c90830ece42a247fc3f928ed0b6650786070c1a1bbc50085ff089a23fc2dd888f09ce0b6416b86bf220223c48a9910c91ff181c30686ef140223fc2a886c11412288427a9125240a448a892c57b10ba22dca6f88f0a2474404181890ca24305f415b41e783ce20a2857c44d0896447c8958487227523c685788f0a22f1e44a38511587e20a940de510d944e00a4484510b82fa0f6c1e482b69e6711342258f32a203112c2d480c509ad280622685c92e4923fe47f860d0bfe112c8a386bf066123fe500928514121e4447f90c2a1e318342ff844b156a1afc26c4a1387f610da500ca1314020bdc5074a13a50a28243b385c72dda23fe47f802914253cce79984c29403122c4ef90b7089a429c9428a090916181c2ff844b09861304799868f140208ec137851720ee196403391ee9e67181c2ff844d0896130404c868e9d0f441c8ab9554925304dc82b49219e66113422590971d0e429a489c9291242244c2a984fb299527ee4fd857aa177171c226801f004a490427250af805224ea47fc4f511fd42b6225870506611f16b5b810d0f8942a62e396eca13f483c218509d800a580a841c9050052286a83ac10f224d1f563ea85d2a09b104cb79443b872a10ea745c44d0b8e3a2a500c8e50ab6280281ec17d27c93fee2118149285920fea29883f0a293fbe1ca93b29fd70fdc7ca4fe7885654aa7dac4891f8d3eb63cc840c9f570e8c0524fa78b8a5eda79ccf39287d3e968c381ba9f2b0c441ca83429f1b0fa4b3a4f8983fe0d127b9d1b90af527d601489f5021a23a27b4c415052d3d968de942e9eb313d42eb4f55a196421c19190669e8b22aca5f4f1f90be4564a5f4ecf8b5e530275ac275042124fe49f80cf13153ac624589de9d4f1074a274ea387f251ea74cc41b2491393e31397ae8917393c245844d090a125c853448b889a112c727909709164252727ce4f089a112c75a823b1e3e3a8c1378eb122023a9c88b86f11d461c243858e992652448a758c44b1e3e3a8c24086070bfe1a3478f84831d6244c47278eb508963a8c137910500ce09d4767803f0c5a09dc7aa823b0c221c1474c92d30fda1f84a1981fd226a0c7c6d74eb19e3e393c75a844b1d4609bc241910500ce09dc7aa82751d9e08ec24086070c223d143ef916125a64bb49389133069644dc75886db0eb13d56885848322193d1615187a69d6f160c0e34ea79d4e3adc8624ea79e3e112c7534f3f8c8e150a792c4252e193c7e22690a89d6b113485484810c0e17fc3488eb49d9f113422590f120c93b261fc93229d6b112c7514ea7890e4262751cea32232121c8974ea3891a120c8904e99a266120c8924e4f9c9e11342258e991fd63fbc2418ff09d3311342258e99091e126c88a4e99889a112c88c848922512e0e2d8840f1705284e27a8a12911f1694a99467d8b76555a33dc5bb0b2900a6226844b0052223c74c8ea30cf619f476784831d4d3a8e2268ed1090e120c0fd8ede8cf73a8c74c844f0cf617742ef85948cf7113433d81fb0c353a8e74c844d216a3c7c2428ea7219d3a66751844d08963b2c85290951d92122c74c9098911f112c3289097005219440fd888f1d0f121c85c488f8052113432881fb21561274504857b10be3a1c4f841fb889a429c8618ea30912120430385ff0d221a349bb823b0e1642f47e190bb04ee09d41378625210a419483b803f00ce458c0fd46518052120430385ff1e661944348467b892e) (ReplayFast.packedGroup 6 0x188437786f10c920a8c73c97ad1e5519263108767195e2e64a6f88bf0fb6270cbd68ebe86c711dc447819503ca011c3b0858d0ece139427386c101920d8c324898b995e521c5cc488f93a6079230dc255047a3ca223bc1e50b1a48a477b84a5032a079423b888f04d6186c023817d1e19186e23b861a911f011c050819b0c3511de0238769079216342c387670b2211dca0080a10336178c4c5888f18424cbc2a4919b276a1d7a4c5c58d0b224d542a488b888ef273c3b083db07a209ac23b8f791f2e3ca4151870112ba13843888f9905ba262a4aecf7901d639da23bc26b1d7e273c13580470ec20f6c1e883d7111e0b6c610932f12ba31f41628e71094639cc23b853706f6397464b495d85463b8a447c3db07a2138416e881d90fa0d8e2c683d112b907960ca84a51dee05f41b1888f1342079483280f31c35079640e87bf04aa26dc43b88750fc248c40f2800100624d0471349b784aa26dc7bd8f610dfe192c64f49b784aa51224d0c7610ed618e435f870723b1223e0be888f09a2275415089a11ca5223e48480f313b50d8e0ca84a51dee223c1b189b713b705f470d82a31c6526de77b84a5032a223c1b180f3121324247bd4363911e11940be881d136e41947bd8e2b04aa188401886ff06c607924dbc0f31c2d21f62c384da8c9305f4324887d1e15192615182a11cad0d8e3ef87e122c221dc4db83630c9219d24dbc0591711223e3b0817d0ed61da431c84d10d7e1c1c4ed827d103a223c71580ed1ca5223e1ed83d105ba26dc124888e936f05f470f8efb1e5a3f74725488f82fa223c4db89d59c3603b472349b7854226860798e0c911f301c60184a7058e38d240ecf7901e638c23b0c17d07b60f2415a84d1111d065625281951dbd0afe2848dbe832b567c77b817d136e41947a68255032a3dfc32386f90ca205f48328255032a3dfc37c86471e9a339c3f784a11c5601bc0cd82bf288a5a2472942bf82fa4194316954e832b3d340be90650ed61d9c38381951c5612843b082992e725c6c1608f81285e20648de916110ee3aac15f4761894205f46919064857f55cc1b141958ec20f444d081950c0255048d484e10532339c691419593a60f6c2c683d107ae164402089a1032a4a5c16d866d117209ac9aa82bf103a38b42a44195802e01041eb8591015a065404e49d380de38e24dbd59f1d9626dc4e7c17d1d7526de77b84990e06372438184990e0e3b9c3238650934301043b5858d07a21d9c377866509ce01a44aec09d2f064a321b1cf8506c63c8a252c0171dee1dac3b48587094a07bc330826d0c2e39244ea487d854a391a252cef70ed60f6c1e8876710fa129432f84e10e120b6c37744a58cbe161c25292f91c921352252c9d302fa0f6c1e4858d07a2161c3b3827713420b7415b89df1c6a3e447bf8f9f136e1294380895d139e32aa4efc9e102fa41947918f7b05460b1c37a89de93c305f437d80f31c3e386c71982c70546277e63d894f139d275631984d493a70f6c1e8847705ba0f5c1e892b706f63afc4ea89d31de1275695b8ea093a73b9c1aa8e7a939f1a1c759487d9dee26ec5c9827704763b443b5858d0ece13949bb865b0c661bbc43e82c10f623afa4ddcb930d2526de0be8f0f05463e7a4d0c70b0bc61e424c5c2c718f50d3e1a78d289313010c03581890139261e2fc875692f303f48c083c1038d25ce2dd86ed240220cc87a84e50ea61d5406e847e92db06bc2d3935b0a5f14bc906494b88120f9c2ce871d037924fe1c68e86926b04340dc48f189b63c0426b48e5802e0aec15b80ad23a5207e22682b68cfb005c210828b06221f44ac081b32c1a30ec01597b52d5d18161e983c5067d122e3b38792889f295c613838d187d113600b881f1c79112e00992b2805300a47e3824720f500a613082491f750096545958d1519005e4b980251d16283c00b82f5130d005e33e80251d16005c9124025804a00a42a88eb0805300a4302844b0e7e25e424589731442102c33e8a0911ca113422789f10b322cec09888f122d900a64bc848b12e619f45048029089a4c7cbcb80c92a2d18164bc86051441112e39f844b144219f45048973136e27c44d0859907c60dfcbad444b89162394226844f02a2112a487c3992819181630294888917009433e89df0ae2122a2ffc37d2c8900964b988e50bfe0094182894a8bff17fc33e890f141117fe4b9867d141217fc4728f330aa21814bcb8934921b108c0a4839928592396472867d1411239649f8017139e23942e68a21121a42ea472c8e512da286a4bcc5ff126925b6014859b26a221a4179830505fe20544c3894b12da3e34baa89b692e7005c4e7493ba726217a490c3e3071a10c2164d79705920a5a489c3e71d2524360148e8b242a005c3cd48ef882e479c2ad9520802f005c8a390828b0710642c148e9872a47c2423c5af2969184620a974e8c1b106c8d2460787f253a2302c0c90052113427445ff805211349a64583872a50b2225c5c10a9d0cc6354971083f7105c8f340e1ae02217a00fd48f1125005e00b81fb0052183430385ff089a1844225801f21e216a41fd81c71e66065c262868f29d2248200fc0290896113400f8ab52781007e0fd80170cfa28244b6844b0b520fec198916d003e071a012c44d08961a2c04c84c4803f3a2c08386a50052113450d8a210b36)))) (q (q (ReplayFast.packedGroup 6 0x1b320abc01702ad051e00b81468d33005c34c49a1802e58ba4b8c0172ba522a600b970a9143005caf6422f802e08ba448c0172b09223e00b969690fb005c6bf486f802e59523ffc0172c611fbe00b933c8f7f005c950479d802e531237bc017274d1b5600b96008cf3005cad9466f802e3c9a321c0172acd185e00b88908b1b005c9804587802e530a264c0170da912a600b953a894b005caa4448b802e4e9221cc01727750d8e00b9274869f005c30b402b802e00aa16dc791081909fe0228eb48463495c9f941dd8cb2019ca289579193d065611881dd05b6122c0ca817d07920f441eb8ebf1d763b1433c8ed5094e126470b8ecb259645d41a089a106e60d3c778423183ba0b6c245866f032a05f41b1823104fe22840be8ed51d7e3aec7628e610c42017c4378ef122ea3b4472f84a508710d8e0ca848b03ba2284337817d06c609fc625436b8b3616bc4b84363832a122c0ee88a105b619bc0be87690792161c1eb806904f64cb419f8c23064e4b2c39c863709a908c60ca848b13c607763f784c90fde1efc77b819509160b6c254866f07ba0f440368231032216341b181dd0f3908c603687ef0f7e3bdc0ca848b05b612a41e883d706d608c411d858d02fa3b4475d8ee71daa3a8431080650ded16361e8858d00da1efc77b819509160b6c25483dd09ce077477b87670ed61efcb53870710f90dae254876b0b1a161c3b3836b2d4e1c1c273888f09b50dae03684a903de1ffc11d836b0c861be42f58877139e1f8444783c90b0e4fac726921d1c7e010c0e49216911f0104987464382fa3db47878f410c424a9c43b87e1288a487472c8e950082190a1b5cee70df217ac768887524620dac73047ff8cde4b0c02083628fdf3bdc0ca848b0fde0b6a3dfcef7032a122c16d84a90ffe1efc3ff84c9891619bc0ca817d0506132462547ff9dee065416d848b095205f41e4858d07a2161c1eb806d0fde10dc3af9319067e071c3ff856b0322148c9068ea106ea4dbc44747ff80da028c04e823b0446011c02088211e6a3cdc79d93371c991fbe25486799da2123476a45ed89f6150e2cf94ca895312a400b866d0cde07bc2a187692a92340a2a1c7111a0512a61eb88b90a6a0f44336956506ea470c36f8d0285b70b6c0ca817d0ed20f241eb84a9032a150a118d3ab06ea08c22a1c54302fa0f5c1e483411a7e116e4d08eba80af00c402b808a85b7150c245819502fa0b6c7828f3d1ea2096422d887728923dda22dc17d1e0a00fc8de92231eed0b6e2a182db091606542f689cf1d963b1431087690b1a1d9c2c8825928ba1fbc3ff845b0cf200fc8de92231ec11ffe7138e372ab24fea3f7c7ef1da119e643b867911523dc23f7c25927f25174310864b27f64a9c18f887710ea48c499d87ef0e763a5a3f7cea10ec303ec0c480431d3d17b62f689ce8c87005c1ee83d1015a45740ee45ed85b6150c24581951dee1dac3b385ed1e6a1d8432186f10df25a9c7a046439e6a1fbc32185870e0e1352321c2550c851fbe12a876b0ece5a9c321476184aa0f241e885870ece3cec38186430dbe2752321c9bb1e8117b6245825905b607bc23686190a86065477b83c907a21d9c2f68761007e190c0fe87e110ee1fbc2f54643891609642a1819505b607bc236866f0bda1d8477b817d063e1cec32187ff1b921c1c7d189bb8c8e4f2a3ffc3c907a21d9c3f7c6f113b11d860be83db07923d6c31b89f105460adc65645ed82fa0f241eb872706460d0469f454389161fbc0ca848b05b6150c393817d07ae0f241a081ef13a63c144dd85ed08da18e47c787610ffd17b633785ec93a712442518f610946150c393817d07ae0f241a081ef08da18e4484906513a61d8464447ff854632222a1c1ef0a863cf47338f43093a11b431e8f348a8707bc4f08491094612743ff85431f0227c42368f6093e318f431b8f568fff128c24881ef13e2005c3b587690ffe3dbc7b6863d24c5150e4f0849102fa191c4fa87ff1ede3c0ca1d82591d1a150c8f4921c93eb278425181ef13e311b47c0863d0fdd27867c987ef03de19bc31e846d0bd90b6e24589e105b6122c337819502fa278413f89e39142312a4f0c48b1d5a0f440ca817d091619bc13d88a107ae2784875837118563a8475f834d1d8927860ca817d07920f5c19f8c230e760c9a4efc37f2741276e6358b8f2cf630ca4eac43724421e5a4e9c9bb0946274a4ddcf3d06463e4a4d0c9a11d89122e76f848b1375274e79d83231f0126ee77b8195137618cc317959e9377005c0be876b0ed2274c75986170cc226ec13c869293771a044dd49d38c12375a245cedf26d63bdc0ca83d1079210dc245870b2b3d26de1c3973493430c8c776432782fa0c9c77e8f11064a3a12193d24706460c9c744498b8c5e19224aecdcf16ba3504ba28dc2911f2f945768bbb2e8a2f8240ec06d04de4cb2324c70b0d7d12a6a1d863d067e1ce2252c6631dcd11de3b4863d0e6d0b6e73584a709523dda0f2c26b1c4906560ca81e5008e52bc16d4363939e3b9c76f93eb1c850b6e0ca81e5008e223c1b197bd05b50d8e023858d07a25e0c04e42db88ee12940ca89cf0ec20f6c1e8876706c60b0416e82db0d820324270898b12120a8c7cb8f6b1e56188438197ba86c712940ca81e5139e223c23b80470ec21dac3b38363103a30844ae86c10cca) (q (ReplayFast.packedGroup 6 0x23ae47596b913ed25664e1971f29bd255e21181ef03e6056c9bf49158812101448a49418dba0b72484d555101e1f348ac96b9140227ca483c5af0ef123ee2b08a0891af182430081ef002a00740f6809d0d1a09f2462c767085646322a0c541118a235a2a0c54111f62652380c92b138e0c0c4ac432186421c02467c95911920e1c4ab4701931a26941c688ce8ca322dc40182c30ef10a96152841b13060bac4b442e78b36503a152c2a505ce1804309873912d20f2421e87670e021e44378894f032a120430781ef03da3c4479782a10546396c7d0898b09a23e6c7ad864d0ca11c0615283c9087a25a41738601054a183c3c786bf1282241c50887011211250630086130e72253c7d049078d52282a173d14f12821824300868f054a25244b483c903de07c41738983120e0b724a0c98f12820a924c7c3a12e7925064a4861b83de07b4707861b1e110a964c783fb07ee25a44a0894f0c02184c39c801503da008c06382a4931f25a44a081f103e60f7c0f682a31d7126064dc86a913610a9615282a32039254e24c93c8928301548c6894107f6005401180c71e2925064a083fb002a008c06383f70c02009c30981ed12a65cf493987391cb2400480b95632005254e1fd80150046031c1fb860f04ee02944c5861303da404c845906b1cc236bc4a9832321b125fe0f881f307f22c4452783de9197158478b48c59196044c46248fb821623ea4bdd05d16e641ec120906892cb04c4088493daaaa0c24496492b85fe0c244b2491b8f3e4f8a48bc409081624f247cc5b329821e7c45d48f3861a5042469c40b0c9352fc8b789208a83043408788f88a7f16d409b8c0288b713e4289432787da5d0a190c32107060dfc469432191960e1c4c7421f8c1e18040f78015003a07cc0f68023069619244a08e5f06421c9c72e832708b60dc429f89d3068a031c0c49003200a027410f86bf20260a8c4b4421f890218ac11d86f10d1640442f5821f10ee00049eb453f864e267222dc32706421c9c72f81ed08320a544c782ff12a50c9e72e83210e4e397c4a08649002a009c0f68023063e23cc04c891b018e0c9c4958f5508b60f04095891688b707b4393845b035a07bc0f9837306e2463429f8541035a1c9c1e481bf25fe21cc4f6492b83de005401381f30256245c1e083730a720dc2193c1ed0c92397c190891b1cba2504479872701320c9a492c60903de184c0f9837106ee10943ab4327802a0c7c013812b0046005406385a9035a07bc00e80270c2607cc193891707820dc40af85c92c0d246e8018323200d23ce00e8e5f03de07cc72e8015013a3d2c19088f3283e054448d842106e618243098e6b0ead246e0f687271eaa5dac73b897b019e246c4928559250a24aa4bdc97b12fe1564942898091e7397c0f781f31cba005400e809d1e960c840f6929d2ed639dc47989309cef408c19190209cbb250472f900e922f005401193cd018d0c8619086010c261cda190c023002a397c3249017018e3bb472e8e7706421084bb5902d1cf65ecc48b4e7b85e6260a190c023002a00744e98eed03da41b48478eeb03e207cc1904e778046005400e89d31dda07b4836908f1dd607c40f9842306430f7c0df90430642267272fc941073639dc72f4e79894e42fa73bd1c728fe546a72fc9410c02184c1cb87391cbe0e6c0f781f11cee108416e86df0dda1e4c8714e7783de41f4bb5902d1ce751fc16289749ce309dc34a4e5f92820e5c4a7ca171287267439789ec9283250c4a789409cbb06b472f494385f62522479c0cf130519264b48e5d11e6250c0f6839b0c9239824a1c2ff139523ce05988f3236e0bfc4a14e6b884207bc0f886ed05b925ce4b9856f2509192630786012e7a19240524e6791ba1aa44734e61854a0a848354e5f88320fec8c64e5d85f6253e0f781f1060a0bc41838959129e259420d94a091e7250405b88f29cb3240405b89688f031d443c04e578126080413c4e538dba1e1a726c22323e10b8617097170f39392e2e0847109cd391ea0e81d29c7f0c44a644e3d8ec6167c3fb4e39884e494a71bc3e7117622fc3e687db037a03944e14e3589e215ea719c1370ab62cea718cc4709d204c4715c6c115a9389e37692829c47106c8a74e1f93ea22aa70dc55b0ba938361fd85a71f6e35fc0e34dd78b5a28226e7c7510e960d3a6e1c55b241135fe8968a212ad935062d88e208f5316bc2cc87a9297d2ad6a878ab523cd340e2388ba899cf154c27d85d326961452657c28b0172035c0584cab8b7a1e3420f878298771bb48e74c3987ce3e9448947c9830e1f242184c23a2aa17623c0c5c30f0130862058c0787c6407a601c40917335be40e94b938816133241fc5a1022620fa5c4c13722e52ad641c87d895171b9c370834e811f0254047802a944f091c96946738c96187c2438672944302b402480169437456c1e081c8941f01a498c4035851600d48d2405782d6015a332c69f0cca0d3a504c5990ba927d62db89f4940b1f2c4558a0093f7168c92689fb04d1280e23080c109ad280678e942313f702cc352957093eb105c8aa88b713861de406486c121e927c627d85ad0a4d278e2d285e493c31d7438f8756802f005c8ae4867802e219a4ecc0172c15275600b902893a7005c8734589802e1622271c01709c5273e00b97be9377005cbd846cd802e) (ReplayFast.packedGroup 6 0x95472a49b9aa7e46e46e149b1857247e426c49ad87ce203440791550f9a17640b781ba86af0f8c1ab41bf837e345a48dc421123526762a989f0933316a4501493f87c624fa49ac5a1126925fe24b92e492e30e0cb72496982fa4f9a4b0c059144d255e0218e10929b0fe466449478852394a474c41911d1207625f881c928709ac7224061891a01820ebc5b703ad17de1e685f6928305f49ff427f8c6a09fa236c1ef08d924f635a95ae926f05f4789487d817e21f2496d69d2bf524ae2108cf6845f18241174925835e59821abc37f06ad246eb8b8970922f10a4b554915842a30b246ec3ff13a9138e44884e287ab0f54ade48c982fa5a82199c17d06651ffe1d28a668dab10943ff45f787b61b52134c4f109ea31220f8c28b2b45049e2cd8c68824b427c2ea403592d200d41fc81f103da0ad40628a1703e207b41fc82b501662c443528e65120100d601a8e7b1395029e1be95aa806b00d44e582c112d207bc0f881ed0c1a23241fc8e992216065415a848109a2138409381ef03da029c3d88efb1a463c6a053cf031a463d2201ac96903e207b401a8915014e0df40f881ed04d2452c2fb812484d326741c688e0814f245c05383c108062c443528269024b1aec49240a7922e07bc0f881ed05ba1b7c49285a3014e1a94a1188b30f5a3c7405982b507fa26748d3830911b9029e0f881ef05ba06d421780a7002a009c0f682b9229602cc092899d1e3a1f4c45a91690e4e5424954491783e207b448ac915120100d601a896883e710a41ef4035860a07cc0f68917006a24041f389250f3e203c495837d12360c2449e89472c1226c2495c3090c1218040f781ed2ef6251a492c309142100d60f781ed0d7600d248ec3a52d25245e0f881ed122b1004afe49098b4e524a088c30d022123e6a4a89c291d70c34bba48e7a65e139a09dc1ef03e204ea464c41b12fd231605780a88c3715a4910454189ea5d3a153c0a7139504ee2148940824f0fe411d81ef0c1a106c588897f2732186a053c015004e232409380a70a82253c30086130e6e410a053c901054e2324053813b066a0df430080150ad2118c47388c511c1239e2d188e704d2567492648e78812101449895311359231646480a7066a0df4480898b0812102c2028a1d126e1d544d942a79192029c47c83348277232409d82a7066b180400a80270c2607b40939616854f285c4648943120104ee1be88c9014e240409d8943118a239a09dc8c911c20a9c39f813b1192029c2dc8601002a009c30981f303da049c39b834707821e0c3c48334918b2454475413b8276245c1be813b12020f9c4c58909123904ee48088c9054e238439f813b143a2314496833482770df420589131316203c3e68a1706fa04ecacc83fd12c10a9e49288c91202250c48089251256102c20482a7126f23243008015004e184c0f981ed024e1cdc4988347066a2874496c7891e9d24ae1be89fa924b232405388f9920223e448ac4090816101449b8a2312ae26e247cc37d11ce23ae4c589f2854f23ac50b88c9014e24044a1837d07ce07cc0f682a70eaa0cd446289150862263440787270f9a3a941a3433587fa24aa153c37d085e1e4c50e840b02760ff419a82a713ce0c044b048eb8c12180430994ab0eb21cdc1be88f9072e23e446480a71202005401388ea91f3232448089430a8227cc51185a1187123ae09388f9124a203440788b70f9a23aca48953112612496480891319a60be44a6490b8b7252e2153c5a107ce07b44c68431249a09a440787cd29c2041c28688f921f20a9c4b448c9814e0ee62d29492814f0ee450b80a7120223243c486090c264aaca7d9602919323244fd8409080a24c4a4589b291930df44fe8a0b060225a42fb899d0f4a0dfc3eb89b32916249449881311cc517de1fe85f6877324040538a17077227dc1848a0a87730ee44f688e10b4607c40f689fd1262260c883904d0fae26743e68f1d01660ba48c189688773009c00e815f085e0ee4464837d124a0c82464c5a307ce24c447084091d0e5d0c4cc43b983e207b41dc94e11e3a041c059892d0e4e45a445a88151192460c48548c9804e00740af81ef06fa51842fb83fd11923e344d943b9804e00740af842f03de1f4c45a9423149e0df4a3085f707fa0ee2527c7d3116a508c35281f103da452c485492d83da0d1447c837d12170f9c46489fd1d0e24b4180890a9287250c2a0951e91f307cc0f693209193232418088dc919f13ec41f48c3816655c244bc3971c9917de0f981ed03c70d0473f833e8277102c1f381f303da168c4c695ef1871029e48083e70c12078c309875711f2287420588c3142e27f42d98a4f014e23844c58c21122609a44c6880d0c4622dc3bc94c10d2e1d0c3a08896814f16cc50b85a31186102c1f381e3291624c4aaa8e4704d2263461c924d101a04c409d862322aa22dc46781d52922537c4ce80a70e861d0434b85f6949f285c0f781f306fa0ddc1b981310782108cb498931133a36ac0e948f9920228740f68a1713fa26cc9fb8747117623e43e6959912d128062d2927693ef1e247a349ed8b7a541201ac6df0069260644286ca919f07bc1cc96a507825a4a1dcc8cf13020e1c733432b8c920ee419549c7861a0caa4d2c2a127d126562d89210931f166cb35498dad9a10c2462c1af1189262e1f396bb2d71))) (q (ReplayFast.packedGroup 6 0x5de017849b2145050e7b19018806300c41378056813712240bb403180ae00c480c80f1218100c601790a31dde2504837862d00da556c330962708420d2c01890450082062487982cd0cde4f549ba809b2166120425f8143219a4154032824c831340bc020806d2ab61984b1384210062430411e8189216612dc9bc848a8313415402e802f21463bbc4a0906f0c5a1984b13834b00da00c482284650906093486684bf03ca0624050424d8a3622b20c4ceef128241bc01890450cc242440d08189097e4b04870423d808200bc8518eef128241bc330962700da00c482291ff2122517c8598483049a064411e424d808200bc85180a1097e08f6866825127f1062601790a30906094472840318062145c5118fcb103a4db486689570a3500c601790a3006250dc83791ff20aa288c7e58943090212dc859806508d23d94411403180ae255c036955b0cc2589c2108eef128241bc021909103de00bc8518375062e00ac0188481218203ac81780ad203209447b1403180864dd2017ca231f9600c486a802f25ee41fa017c23d005e00c486a92e9219a288c7e584bd031243ac28d854b20aa00dc83794372122091448a4189806243545118fcb00c309d40b74031847a42cc860818920de00c4413887b08dd00c60308a231f9600c425d90cd090208f4859864b005e4cec4ab905480c306248378a231f9600c486084bb219a120411e90b30c9600bc126887524624cec0309055205e00dc83f81ef1442275480c424d8476062483786210062120411e92a7216506260188a231f9600bc0c490e11c520cf4a259147013204a20c4c031090208f4859864b14463f2c25d90cd0312415499d882710f6430438193908313288c7e5802f00a201ac0c4824d20fe099c04d424d94463f2c018802f01f606243f490e10c3a01ac240823d21661fac11d824d04b2424211eca231f963a3c258803121a907e60769018806300bca1d90e1006208f430e8051287a52bc83790db0dfe0a8c19181f90fc61f8443f88770d5e17bc33a416f806e41ba018c73d212208f4017943b21c21874028839302de00dc83f826b1f9600c4a5790db1c9e1bfc15187e30fc221fc43b86af0bde19da0b7c39304b609ac0b7439387263f2c3d3823d18950e4e017894304b700dc83f423d805e08ec11e909104b241bc12d82431f96250c83f42598c821a0a11ec2590e7905be3d38fca80770184817402f805e435401d906f00ae08f4859864b02de145c1c990cd092243043818467104e21ec9c890e1087e4ebc848439380ae00ec8378641247d083e11d825f095d05be01d906f0c82015c91f823d2166015c01d906f0c82014c588902f005e4354866849121821c0c0b7823b0bd61f9c43a416fa1aa1c0c85990cd0922192c822820f20aa146c9c1816f104e21ec9c890e1087e42440d08a50841f084418f820f21aa1c0c866849100d2026c9ed81692122097c2f5887510f24584400839318ca4f0c17990f32f4241fa3f6d26b20fd1f9e133938d20fd1cf6a1e906e847b015c01d873d20dd015e5118fca80772c44817802f21aa411401d823d00ae436c3f388770fc2511426890188fcf43543f390b308de43023f3cfcb21aa09543d384e10fd9015e7e5803720fe435412a803b03ea1bfc72787e70fc21ed443b87a7193e015c323905521be43ccab793be8f4f129c860423da1aa095444a87e110ee254c86d86ff047a1e9c859423da1b64354270823c92a709543108639218250842a690b2912b095453347eda1be191c37c8c9e8f4f188432586748ca71c0c860423d9e7e437a017d0c1005e282a0bcc87f112900be822817900e201a403a807320aa3f2c859907f006e41bc01782471f16194a0bcc23d20de05e4329d0cd097250f2257ce25212105e611e906f095e05e485944af895e50f20bcc23d20de194c7e58eef12d241fc123904502f200bc02c849325cd194e25e943c847b430401b907f25ee27c210dc047013d00de10d90a314463f2c01b90b3162240bc27090df21823a3c86a8047096201bc0fa82151e1a280c25190cc843718b401f8a231f9600dc859823d1dde3bc486080f12032086c72787a721b60c0c2698b7321be194c3f68953092e4354866853126d92dce588902f006e1384859421b962240bc01b90b30fbe458410d88a589c2437a10dd0c1162240bc5118fcb006e42cc11e8653058e1fb4969821b092e018c1a590cd114a4152588c0eb2181299ea228e4f2032134486d481981ce40ba24dc49b218100de01b88191f96123c8604819806e2064527d0a3144f120c8604819806e12049b58818806f288c7e580372181288e07990c09033435440c90d5091a430240cc621047a4a4201bc23d006e516486a4627a71e508201bc23d257240bc034803720324e343ef8819285e428c25e84d127a6436c13b86271c9e0a8c848803b03f24114191943b21c100de11e93c521be3d8c85184bd27e200dc32d8e4f2872436c87087050d9d275638189d4941703ac81747ed847a4f1485980f31f9601bc37d865301e240640208a0321464f2c86a84b727aa027413b909114164154a0a8f650fd9282e95b8189219a4fe48224a0380de07d410a8e8f0962435404f809d0c42222c13d818f00c641524d5d26112c119ce4d5867293fb41143b0887693e712fc4f8c0f31f95279e1ce875a93ab) (q (ReplayFast.packedGroup 6 0x564a4816b0312007401b8a17126200541cb89cb11c226cc0188a1c803b05ac0c4801d006a0a6410f401d9366182430987590002180439c81ef003a009c0ae894f21c607043ca890902cd070683e835520a505760f7801d004e0c840ae83ab20e506268a382a482d705ac0bbc177054905ae48089cb054e05ac0c4803505d21e5409d8982831307b40e0416b93960a9c0f6879b20e205ac01a81891421070650b9071006a062615082a31cc905de14c803482df00147a3416b860200d20a1c2ff0069026e1e7858f0f0901867eb90fd21de09047f240598b5e015a011c4150a8100563008015003a184c011873713a60cd202bc4f52e6d013e2cd948f297d00ee2b79220806f0ffc48e4033840655ea018c3e9136d00be1129776800300c486a802f2146000424c90c080073adc906400180ae430400090db000641fc01b906f008a07b401890d50c9a016401790a30e064d8402792d5203242cc81780ad1db20acc03792a309a62372000c03121aa000c83f864d00b200bc851861f0dfe19dcbd6887710ea40bc8de938d21664304911800111162292001c059006600c486a802f21463bbc03680030c8a192c85984b52182433438180610076436c47b906f04ce40f431f90e1235625fa01dc03121aa43043818059005e428c2f58877237a4e1480c803b285e41ba01dc267109d000e01890d50ca6000c02c802f214600c486a861f2791000e02c802f214600c486a861f0072406401f906f04ce213c86d86ff0cee21d49188877237a00f4822944b21c2000c019844308aa142423590cd0d2e12d486f90b3218243cc01d405981363f2c01890d502d6016486d814320fe08ec01890d51dde3bc4427863b008a4e8c80c821105620aac12f909111920d7c072917905a640ba0a1c0310492435202cc23b0062435401790a304c2092412a825f0dfe3f2c83f906f2122016480c80e510b640bc87990de80b310fc87080330062435401790a31dde3bc49f6823721be191c0a190b3096a01648604143a18200c486a8647005e19cc851409b8062098486a403380ae00cc0a18c4a8067050c01890d5013642cc325803320fe00bc851826704d641bc848816f2f3a22644fe416fa0aa019401890d5005e4b5c8514143806243540a1816b84aa41ba0a1c23b013600cc83f806d00624354017804504be083c84890cd087e50044a1851b10e6152c6de409b806641fc036803121aa026c0a18255041e01148374143806641fc0a197a320dd050e04d803320fe01b40b5932d208a4ff498b88b90a6e050c80c804103ca4244a06943082d7026c019907f117200c486a8eef1de2099c135906f2122050c80c90c10e0614c41b2802f214600fc01890d50c3e1f8490e81fd208a0c7c0cb81c10251050e0178f632145026e019907f005e428c04d823b04ce41bc0a190cd005e428c04d823b006641fc133906f04d642449fc904500624354b2e88b902d61d8443b86530bd505ae01790a3219a099c837826b21225194870823b007e018403681ef0a9213fc27e802b015a05ac43b87e10dfa436c30b93d882d700c486a802f21464ce42f590df0dfe185c86d409ba19a0184019906320fd018601890d5005e428c0208043008a4064822906f0a162692019c03121aa092401940599c264332019c03321664304027c03121aa00bc851861f0c4d00ce0278033205d013e01790a30062435496a90c0806700c486a864d005e428c30f84e121be222c37c8001279100c6018907f02de013c02c80331f9600bc8518635008a501c8598061219a12fc04d904502d6066c21f80a10d224384034865b188a40bc96f90de82d700cc7e58061219a506482a84bf009e00c483f909106ee0d346b5409b80663f2c03090cd2832415425f804f00b200c483f943721220ddc1a68245185501860198fcb00b2501c2a8809b208a50dc03089570a95026e0198fcb00b2501c859804f006241fc01790a324d6208c8de845680c34244018907f00663f2c02c940721661964a31827f07fa013c01790a31de2512c87085090cd641547379467259e1a12027c059005e428c02790cd092e430202cc0331f9600c4030907e809f1204027906f0c6a0164a0290b280b300bc527404f80b24244240802f2146013c01790a3007e00c483f823f00663f2c037865f256e4cb49609055208a43840b680f50a1e1eea02cc03120fe05bc0198fcb04ee00bc8518635284e013e51390b2806700bc851849b006241fc123804f212200bc851803120fe00cc0bb9045031241bc139809b00b208c4312816a831301643168241046105de0279091006241fca1b816e82d74e6486d409b806241fc12390df0066013c848803120fe01640c4906f286e41144d5933e806700c483f816f013641540279091006241fc02c802f214600cca1b8273208a05ac123808b0f6646f462290e1192a07e204dc04f21224334018907f01360624837863504e6258486f865b0d2227cc860409ba19a4adc8598031262a41fa027c03120fe016401790a30066092c0bb804f0fe21ed44139561011643340b89055256e08f2027c819009e42cc018907f09c2258486f404f831241bc0f6803120fe092c02c802f214600cc42b945b25da4154160834b049a20a43db809b011641140b4804f01f620643df8bee849b00c43f6423da4d642ca0c4c03104b5) (ReplayFast.packedGroup 6 0x109c0bb81d88c1f167c32444c98ec6110c22484470b3e1cbc26443bd8b32144c41b9234876f112422385d5077a21741db83b51009134e25b85ad0a2e286422484470ec6166c26993b08ae7108c3f243bd8892111c09283bb077a4ec22aec59b0ba9142e36e975489a712ac22184451dae3b3476384ad0ae512de50384abaea612ac4ff84d3120615742d98765096e1e3c4f781a70b42189430f8497136a22ac45d8a19141a142ca5a8817130a24144b5455d8c1e12da269c4b70f1a06d42d382ab26fa041c50f864b096e15744f78a190b3e1d8c26984430892111c4ee89330aaa06a4322464b895627fa30fc449088e1d942d988048c1f1e3450f455d895616cc2db88fd0556249a285c1a70eca12ac26989dd13fe238c2ae85b30a1624cc89681311432168c30744ab895627ba30ec9f5140912ae942856b0aa212ac30e8a188957240c50c84b70b4a4df40839147250a15ac2a884430892167c289883b107220ac458864b0c3e12ac471464b8b3e12dc2dc84d30bca1e3c32583f30ede1aa4506464b92ce13cc4af463f88fa027225bc4b71399183e22484450c1d185e2a892848c27477427090ec888316d409e92b50882149a25bca19096e16fc2d285e50c2e4a143258789143e27fc2a884d30aee184c4f74617896e073494285510ad627bca9889b5143210142cf8616896f192c2d292850aa2134c25b856b0c7e06b433585e9032a14c2335c6df0a370bcc4c244b7a50a1544224844713fe24cc0d48409096e16d447189ef143238f430987d70a36287a332c04d22c9184e309859f0c92240c9e8899e8ca7162428fc51f292114f62d281af0b76557c06f90f509ce1bac5c8853d032a1652326c8e721e9192e1848a0c8a3738840ea851b130915764ff855d11c519262218449297e1cbc92144ab8886111404384aa8b1b1dcc1a5858c8c8f1d6c000461788861124499861711c6240c32485a7133e560ca988107136a144c3588f8c8c8b504c289463f8c2e240a25bc5b5096e1104883463b822e051a313c10f0f9118963b28449088e16cca3a93f68c3f134c4ee461793de238c22184490bf7168408685fb2d71134e2698a188b1b1d6c3a3800089a7185c2a885690ade187c26989ef0b1a102c2b785690aa21d8c2218449088a111c2cf89ff11c6240c2d986490b4e267cac181070a2620d44028ecd095a3b1a269c4d313de24cc4ff88e3143e240c2df842b2d3a0b64310c211133d187e2b7855113de187630488e28c2f134c50089328c27168c20582ff034e0fa43b18449088e16cc40287cb101a22aca708f1d08620bcc3b6923b01660c944c286a512d650244cf460f892e210c29346098b46110c224810d0c0317eca35458d8b1a27342f5c5a52649163e2d184430892144c08688e28b1b273450c858f0bd616fc4f794b90ad215bc50f85a3036a069c4ff88e30b6616322f7c78f2e6117ae26989328b1f134c49982ab120516363b18449088e20143e5946b120516260d48449088e16043ee81d28b0f03240ea87db117e5c14b424541881217d42f888bb0fae203ca4881d326225552269c4d32509146e06486ed21e9134e2b784d311c5142e2da84b709c721243ee81fa89a715a426989ff0aa216d425b88490fba441c09b84e313de165c0d48449088e38f44e89325148a2892271c5b5096e21243ee81a9092e0ef48f344d38ad2134c2da89fe89a7210c2a884b713fd1326a398806896f112422281370a4d12be2e39666895344447fe824b2211129614583c3062e0adc8c5804b0055126e8aa88b711f1125e22384490fed1246232925c89171084a80446f87ea38ea22bc561297e150c459857f107a23ea22ac3e92b5a59aa21fc43f07060e1c69b443f95220dfc556443980ea22ba1e7cd551bba1cbc6ff43938b7e055c90643778bae16bc2d88bfe802f17242d4818906ca0f441e4920d002e071a1b2c1ad12f216521aad46b069f15847b9434d916e455436f95eb17c6270c5229491019204c439f972909d24f64b2e919126dd0cf635d91b0866b167c1c081e7861a5332033c06703ce49aa162c4f52a45086610c82c51462044c55942c58216043c5ab4219965e2a1c0868d3c80bf0b1402f8218802b0054510408f802a023a191c0150cc90c8600a8a8a85a700546e742b1802a35fa155c0151c190a9e00a867c854b00544724017802a005a151c01510cd0a8600a89d884ff00547594267802a237212dc0150b11096600a84e2849b005435c4241802a48e211fc015139d08f600a86cc82af00540ab4147802a051a11bc0150d3108c600a89a0843f00544544211802a2282107c015112107f600a888e83f3005443e41ef802a21ba0f6c0151249079600a86d4838300543f74189802a1efa0bbc0150f3905ae00a867882cf00542c3415d802a13220a1c015095104ee00a84a4806f00542c64035802a10e2018c015069d00ae00a802a804f1a94b0e401582ee005200ec5a7264d005600a803505f2272a00ac01502d606240f7803505321c040a182eb2bb225d200ac031129205ac00a801d0b7a169c3b381ad004e184ca69878911ae186cb03401da28e00dc0c4860f0c021afc3cd801c806f04ecbb596ce806318044a4816b002a00c430980370e7204ec0c481ef129e5dac83e902d006a0a6473940318312451c380401d83da437483882a30069)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37d46fb859b0c4a18f48aa885d0cfb02042ea4625a29a18943eb87cd1aa254fc5b64679818a46c233bc2231e4a0324b084673a7365572329c5b10c2a015c63b464994f6185456446438c2a343a31ed5cf288633aa312d5cf1a1d183e5328057159118262b08dd28be7106c5f985f3197e0bec6fa859b07e635ec09a9709050a2b5462c979511561b0434595930edd17cea7f85f1997e0bec62c458f9a1e0bac65f4581884e38e4906814102ed15062d38fb7038e012428dc423072602b492944a582ce1292264c4190736284a1acc3592421078e1fe81ff0622078a25bc575219d125e1fc871f072a05ac10595fe88935e4c45944478b4a3e0a222c0bb046d009e2cd836b004e0a5a221c80d22aa3e1cb6743bd8f1a47121a9c4170eca06a48aa88b706a6200a1ddc311072e0cda189c28b08421f448a98cc5221608b40b34217880207fcabd828b2b6a461408f83a5068a0cfc1e58313062a18dc8a986430cdd001e1de8217000e12dc4e68443077637f428d4443896e17cc1dec3bd141a001c4e68541042e5c8c17a8984877b085c2a0842b096e42743398a18801710943aa860e800f2864003800b096e16740d38449088e1d8c1de93b10b5a085ca8689fe877b001c24b84c913fe17c425b40078c4a001c10bc4971265001e2c084b700162864003821711b20ef427a857b2696163a10bd715096e002c2ce8449088e1d8c0d393b10b5a0fd422184450c1227944f4972309ea56444be83b30af6258c4cb885f10c61f348ac882b1e3a53848b4876f2f1a02cc08387270d4a275cae58feb1c9611c44a294e5135e085c88145818016286400388ed0c1227e224bc63d096e16c4005859d034e11242238a190ec60fd42c087f9092e1f4c459885f22d2175c0978653137e192427a84b68cd718cc19046538016069c2238449096e16742d8849710be16043ee83508c7b12dc2d88007001616740d38449088e28943b183f50b021fe424b87d31166217c8b4812f13f118961dd84b68a83001c50f44c9aa1a24ca003c4c9000e12dc2d7800b0b3a112422395390eca069c9d887d7117617cca86893309a7537cb7589c2899312dc2d7800b0b3a11242238765034e0eec9d84007800e273425b85af0016167422484472a721d940d393b10c7a1f4c40783e7081610c42ed817b11c5001e0b484d30c4a24cc25b8449088e002ca9c88bb1d9e16743b281a70b5e4ec41f38541000e1f042644625896e16bc005859d0892111ca9c8765034e4ec43eb88bb1232537c2a089c30d82270406493d889a7189425b85af0016167422484472a72217c2eb8765034e4ec445d865309e226f4b078977082a0edc2694653896e16bc005859d0892111ca9c885f0bae18f43e986528c4b12dc2d7800b0b3a1124223953910be175c31e87d30c4a194e0788c728c4b12dc2d7800b0b3a1124223953910be175c0d388bb134e104431284f113820edc4de4649acf227a231ec00b096e16740d38449088e1d942d7858089571d544a3400b8956002c50346218f361032307c5c70c9117d62e281ad1c9616544cc84ff0311005620e85c5002a3a9a2c4c0930d420234015400b8016240a1dac0bb018200aa005ca19076a002c1dd43bd91da59e446f43518b62166c09fc4090d45002e1da83bd143e17d44f740078016001c2248447035210244028589101a04fc1a884308beb166c3b18449088e17cc7f393d11266267c0d485b129590ef61da83bd0be727fc2f8c55313dd15062248447035251d420b865289a727042a989be877b0ef41da855113de157c269950d029654aca9884030a8217c4238859b132626f44d4872f06fe11522f8c5af08921114223854b0e7e1ddc45d8ecd1c7915060ed814b023e537426f819f015a023c4ee44d3a7a215042d7859b0ec61124223880509a515060d4893289a722aca5f899e8993112422381a90fee15021dec3b50777238c2b089ee876f1de43609684802f035400b43b58992240c2698765096e28642cd89ff076a0eec1db863d118d0ede1dd859b0b8a54c446883b711aa1074b4e88d90c1e084446643b7882216bc3b28449088a111c9d884cd076e3b5c76683510a6e3a721ddc59b0b5e1dcc3b284ab0892111c1dd89332a1a19aa1ddc59b0eca18f21dac9ff0b3616bc3b28449088e18f41da93b10b361754431882b0776188449943bb820e0ef422184451d8e3b5c76684ad2f1a275a1dac9cd0b3611242d785d510d22054223876527620ed41b583bb099a0a5c2fa85f11f1a1d2444e88870dea17c42f982f30d9519d63938fea8cd74ec43ca8ef2877b110c22483bc8c43171422184451d4e1074bcc80ad241a0a8402690990a6e4252269c4c91206134c50c4015802a4832269c9ff143e12dc269866b0b862734499841f2d3a27bc30786208cd712dc499866b0ce7267c30789ee8cd710ac184909d141919263c187870db61e6a322c9470f3518f62248447035216c49d8461f89fe055408d937a89a716c430f44c992061324269461f8352187a264c6450992247c8a396e112c60bfc32589be899312dc322866b0b5a451c9e896e10c92110c222867309921cbc7638ed71d9a3ba431e94468ce7264432589108c93166c32482ff12a919ae49c914712de19ac17f89d08cd75b84325c41d03dd191625b8a19035216b430fc44708921d8c2cd93b083b3) (ReplayFast.packedGroup 6 0xd7223bc28b2bd6037c7a984768a7b0c1457f447786120c1462b421f804e03fc235878308ee1d84013846b0b7e06bc2d2853d01be557c27396dd020216543b4821f0d7a117e22f84d48ec303fc013846b0f061e7423bc3e9228e1d843d0847713f51d865b8876115e11e76013879d08d51e8620584051af91e7606f90f48f0b1da48f9478393da1ce23b9c1ff22951d864db8b3c8ebb0c241828df317e2315c4db97591b091d56205840917e91cf63a488530dd11ce61848dee8e6f139c25a86948e6b0c2468646af8d5e1c7e43f870088d7343c17980fe800f001c2354109800e0422006c0070019002600380088e03001c41646ff800e214237ec00725f51ba6003882e8a83001c3d04477870e35ea1eac4010a8103fe565802707aa369c07f878f08ee1ba437ac6df0bce17a4259c4b30e291b9e35d95868dc349540af4477804e03fc374858f0f1e1aec38b85a50bce12e426a40ff804e2db407f91c7077a0d1a1aecb8b13ea316a0f2c41b07f20a2c1ae919681ff009c5b680ff068e009c5b680ff08ee16943b3920b19561b9c37086e917e61bd40f2845f09aa1af46f78d0f05da32fa37ac5bb0b4a57341208f6701663c743e591551a1e1bd46bd46e9804e2db407f84770d6715dc2f344778f1a0d1e5028bf313ea37da07fd12d2ada10742df85a501aa11dc05982b11e3a39943e986a5116a13548b4804d0e4e062495180ff23020fe40be8e83068e1ba223bd2850b7e16942d19571237e1a94a1188b30f5a469ca3594e1020e11dc496815708c215da23bc3d7079205f423b83471a851986ab894af237d0d7e35280550c5e0fe44a6828b25061834359826d0cc2576c018876906bd1bd620795a08dd3042c0868d4288bb167c397845c85c3109c0d786bb07fa0a2cabf9409198a442c061815d2b020b8222dc4d50b2a114422d46d5821a5bd21eac02707aa369ca46802717e637bc8a394d71bee27d44558cbf1baa0fccadb46a38aee4a12341c4250f12580a304c3ff0a810f5601382ab1b4d05e62d191a6804f37b4565860902f2009c1ea95eb05fe0bccbd48c768ceb0a2c21381af0ece172c4a386dd0dd20f7c8d2872106ce1d721eacdf5004e18240bc868309ea0f5417f8cbc87ab0fa46fd96130d4a041c6e9856108ae0dac6a78df307aa19d2341c02705fe009c6fa81790d06109c06f97230d461ae61848cbc8d47166c14583091be647849ca4683861219d61798d0c804f009c6d343d5884e1d9c1458401035e0f7c2e585a907a9182601386090cea2a9c1848ac88ceb05e48e38d0f004e37d4304867505e6369427a83551b3119d65a58b6b05ea2c7a304c02702f2182455382f3238e29ea304cdf5004e05e4304867516da47442cd8da70d060c9c2038d0e8d0710ac35146758d06471c33a952f0d7251ac6cc46b98b361f3442f8a3d0ba91a0e5a582f3238e2c7a304d1c70c1232741798c76804f009c6f6467d8e76432a013c027238e05e2013cdf502f2009c5658767083a19f41fd95428cfb59e45b6865306aa3752329c4f51bdd184665f95911bdd009e6fa81791596009c3c8939d1bee166c2d7861109ea4e6c5b585d50ca6217a308c59b1bde18446874027804e02041fd841d0aea3b6caa14649810215d485b40279bee16bc324802716da166c34187cd10be19f2341d46b2a7e350a013cb6d1a1e020435d841507ea16bc2cd85d5052e009c42f86c10f9a1e7c78e81ff0166136497c934c8c932db42d786488ca71f34a358dd28be75a7c10841799bda17cc329817917e61a0c35c92248d9b0e1ca5246b995961b7420485b108521a648e780c903aa455440689210d4742746a8469985fe32fa0bccdf50be6194c9198bf30d060c2434c8df315920bfc0bc8cbc8d331a0c2f986530d321b7c17f86a314c91a666fa85f30ca62fcc34192330d321ac636f86a38f2a575a0bcc29906121ac435188fb01d610242cd89c329121f5c8aa87db22b2203445f898f24762484a6f87190c464c2c0bc87348d630fa44db828b0b36175c42e9371084235ea34cc69905fe330a34cc3e9136e1a6435188fb05fe32c2351c85d22aa03ac4e146998b365d949ca82ff060a032436082df1926088c60446838be6369a339c00707e6105c2cd85d71146217442f88b722b25244a07876f0e32193c31186a710d5194e6fa8bf30ca619cc33ac2f31a1d19ce2cd8cf5019e104cbc3955c8ca72a9c1798a7a8c4b252c307c0e501e25d92304c2ff2f1d17ce6f6862517e617ccb3c8609228e37d42d88def00ae32fa304c5b10c120fe46fa859b0c1e13d42eb885f233a2db2307c59b16d64e6c8ce92348c1316c432986090c1d194e2d886528be72fcc2d886250be619cc5668ac9159e166c27a805720b22992339c62517e617cc33983fb222d19ceba686098b62194c2d88cbf00ae2dac30495268ca72dbc6f882c5198117ce565865303e217cc6fb46538ca637d46fb95f316d9194e2d88b6d0c9332fc04095268c7b467442f46258c4a37d45f9863d0c9234348a386528c93451c30a82eb197918f632485b10b3618f46868b1f09ea0fd42eb885d10be45543e69159242206ec8d3916919d6041c33a8cda8c7b166c30a80cf082619ca312d6790c4a5ea42c7462597e618945668a3314f62b3c2cd84152b9e033c3eb955d0f9a4564a7091690a1a2aea312cbf32466)) (q (ReplayFast.packedGroup 6 0x430c85284f109ea0afa0c7d0e3219e01448528509031e17f434690d7093a37020c7c0c30d6a13620c5c4d9287a0ae2077c1891001038e8a3923721ca00f40988151028a053c0a590cf0e76438c421834908d2038c39c880101ae21ba071c73b21c6433c061901b08ce04c41a488212126063c0c58fcd208e038c077850d03a22f82234c4711a7e53d46e5434989e20d22233c461012a130a1b4c1b12dfd01460238051033d022e27293130641016e2408169047602647e6805b08d220a43db808b267e00b409690468693157c6b88b8317d101961bf88f2807b221c238848106d2451c09485cd0a2e1ed42a8879910fe411c85a834b2a6201944118825237a0d2401e8fcd00b64c0c72580c9218643949a184f517f100f624084bb097e429486b803d1ce9019628b846708d2195403285388f6b221c23883690b9a2204a9896850d821e6486787eb2f4e1ed456a488b948e15845f348878b9a15e48a38369025217343cb90cf208e2a8c10c855f0aca0c2455f488186d2173443fc3ab087e597a400c801017a00aa1b4c5cd06d107ce3b3828b03e519ae23896852c9a19ac26347818f02584a2fac5a90be90da63cd836890fb16c4b7347818b5203144784369a4260da421fc781087e359a43dca7f10f31584682487785e6341243ac75517d121ce1848c6490df0c241798d1890d70bcc5d9485b860a1ec23c0c43f10b514e6000853920ad1c3e36d92ab0f021d2c0b382590d0e1c3a1b4d21306d1219e34580992e91218ea5383aa90b72a741c68d2890af362c1c38adc90a343cc1bd484988ae367a421cd371b6e1cbc6cf483b86fe049241ac40b10ba476c43447b582621ed2417c585281520b62bc90ce86f70c441bd46b58d7a1ad40184801900200aa415c40b124114f629e84a88b1715e4a9b85472336162a40ec41519c92066a5f8ac488af043c22b48078abe15ea400c36301611fe69628ba90a9e154439f8b928fe352fc1a8c8ab1166455441e83508fdf0f8c4ef4739829e1ce23f6d79f08e21ed205fc0b9017d1fae56f85611bcd1f8636f97548f6b152c39f94890192311a3d7c3cd2d3a0d8a118c231079653aa3d3c56d2c691e8678f85d68eab1cbc5e140338516170c21486dd128e59a43a587512bd2059c01982588e7305140154735828a045c0d0471d8ada00ac04794fc8d731cbc56046998706271a329c5b10f5e35022f8c1c10d2917be113827c8b1f010c44044b7810237b21b3d6d709a9077601f862d03b90d5e04084b6868f24f401840bf817e00aa10fc10f030507a6042838f030907666fa821f03d207641b3834724f20e9c2f8434783b232fc1818dee83b307a410f81d907f223fc9da875b06ae106ca7485ef00020d1c1838c5886af07a410f81d90b1e1e3ca3483568b1f23fc1fc93b50eb6000468782f7068f37cca408d7883b307a487b858f0ca607645b689ed068d194e87b81e90b1e1f8410f46118b4638dca48458f8e72369a285c7890db64ab438a975725021a2c21c41e99bda087c0f4850b0b1e184432991c70f4e59e434c8b6d2a4e5e943078df68d332c4c5ce860f1985194e1fd94e90be118460f4821f0a16163c20d8653074e284c30846538ca630241818c568ca70c1c17d8cbc8a17142c6f646438fae1f34ba58f1c8a17451c0f4821f0a16536c8e387b507f2194a285d14703d2087c32196790a162fcc6fb860f16d9190e28586990c86343234cc2f71bdd183e2d8859b082e1c7478e80f101ca3f52285c7e306af343c1788c58842b0a2c3d041e983b207a410a8da705fe2c4c5ce8699197508560ec81e90d72369c1848305042a37ac5b48c5501521b7cbaa8d4d1aee0dfc18694111ba108562cd82150eaa2fcc38e860f0a1508562cd87350dbe0c142148c3b266a42748d280c90e7e08541ab84092eca1c74078850b9e3a2db21abcb8b177e142c1ab8bca8e6b0c245b5862517e11ae66d382f3163e342c5d786998b4618920f4c1e906cf1a646d341e9a1ee07c40f4421786ce1c84b8c41e983b2087c3f587350fda1ae46d383e906120c146f58bf118ae166c20485b1244a37cc10b97591a9e36141bf8455086255140f4880c8e3f047c7c442378c461c7a0ecd1c721ed000e213828b08021f0400181d902ee5a5411b40038282045c00147ed85fe0c0c6d246b98d72327239ac7eb0e6a33d23f5c2f305ee36923f0c0370f82006c36f80dd0fc2246ca7147e987da06f23f3c5fd26b91f962b794b88fc70fe48ca47238e46140a3f0c02f006d0d4e3c9975283d322dc3118ecf0ef21c6432786970d96221444486fd10a607a449183530e911f7634385892a951f0620097848e3f1c7c98547bf876a46da0a3c0b90b0a051c11b81048f7735443978dd48f6b0a2c1fc86bb067a0adc06186df0f674d64a26860c8f4f16ac91987838f1653e2308d1c70c2216c45f88b9d2b222bc2308c6110f05194e329859b16da467442f85d70b622fca3d0c6ed122e18323cec7f50dfd15062a086fe8f072dac02b8b128ec310a484e475d8f9a3ec2222c5c92dc216a400b9363088a286a321c64317e51c06978952c8a7b098c7f04477abbe3c521afc6df0e260d7c38a421f9bea087c565446b8e320d7210fc0ff043e1a621aec6cb110e1c0210fc02701fe11ac3c1821f08ee0fa41ae86df0eb90d763aa91472eaa14f450289fb0722) (q (ReplayFast.packedGroup 6 0x9e431a937681c7134484b40db86c60a92026c033074e17340718579055a1a2c21983f90f5e013440380db012209c43de47eda51a0ad206dc57908e217043458f152bce134488587110da61b5c12684cf09fa036a026c579012e3c5402695e6855b1ebc01983a70b9a038c2bc843307f20ab4048809704e2201c3ded28d24b20ad2156c033074e1734071857908e217043d7843307420e6c1fc8f150f7a2fbc946968500e64b6c2a785850b26151415682a909aa5e2c42a827c8f7b3c5421980c3100d182e30587bc8f5f00cc1d385cd01c6392c2bc40e380661fb48a3843300660fe41d083a701c61a2c3d78471098e024435d968f1c95038e07187f92f7213c455c48078b8248340aa81888fdb17343f687908f5f0fe42e28ea7241a05543d78ea71e2a02b4150804d2c991fb601983a70742451c40384330736170c40e8e4b17de1fb423896850a9613f493e481d87f23a9c9068155103a1ebe04b82710f5e050c05682b4903b3a9c78a80ad01860a82403c54901c51fe639d90b7217e5ee454886b915b91fb65f78d028a935ee42a4453da18a092483c44a98ed21ad4885424f895214f47f2824f21f91f560398069050114be20e85c5035e14ba3dbc20104f51ed6ae380308e1f0a2cb59809f008a5902373c5611b7d18fe85c909720ee3aa481345918286152a2a4c5cd0a920bdc42645678b621f546a0454994f2157c53b41db8a8a170495881db032a0f7a2a2c5912eba0f7a234d685032910b61fc843705020f348fc82b6857b340c31f8ba883b75d742a2854908fa475a01ec6872ed900ce3db85670dce1edc2b38033007a451c87281db218613c42348bdf057a433c2ea885d10be22dc3e68d952d0a15b436087b529be0a5c20a8baa857b00f42b387b708d23bd401983fd0aa25e7cbcd8bdb0fda392c0a7962d02a24a3421682bd198a130a234c6bb0b821c3cb1f846883b7451c2b390e50f6e1aec019803d2a623d1c3fc84f11b2a5a140ed86c12f3636e440e82968ff3159c86147ed8fda36e23f8ccf91a822f623dbc5670066430c27a8db08e1b0fd438647b59b462d546dd946b15611c3645d970f117d1ac647d91b928d519a61fe917a8acf17342b387948c4b0da40e04567807a1734002879a8a7301a4bc041db89be0ff4a9581db079a45ec0c445358a6a1392286ce4b01925e5a261c5c104b2083c23d84e4897b19a432e84c681cb0c241798305183900ce01e83fd0b9a12f407280330d6109d63ca958681cb039413a859d0c4a0c245fc44bf8b9a489225ec0e504ea1674312886a88d31b6c00284e509b24be438640e588d2475407240f188a21362072c4bf08d209d401e95310b9a1e542ce8cf105e61aecaeb87170d82130c63980b301ca03c415c8faf2cae136481b84bd0efd130e3e588b7120e347225fc46902de00f2234d1c710dd09d68a384c308d2217401e85c1097e1aec286828b0dbe55fcb4284e52786575c8a5847b0d2209d4057450d90ba455429c44bf8b9a598c8aa8539244a1e6477a87d10ace12ac25f90cf0af21434184830521260e94581456785821204b428e4b08e20b5c85a885b210114e65928d4115ed14365a089c515ed130e8a391c7093912fe1848b7a88d3451c8728469228e130c25f84f516ee5a1436f849c898711a48a38e4b01be127225fc5d70b622bda234d14708d216645ab84f1095615ea234d147095615ec2ea84f10b6211a457644ab96b2157c5b14469a28e11a42788b5888d3451c2eb85af08d2474424e446996ba2d9c278880688cf170c25542bf8b3a1892120cbd51772514c575421990ea2ff20c5c59d0b322d22096cd5f08d2379a02dc6350d1900f601e91470d7608640c596850db61b7c72580c90b9a439439d879521c6210c02d979710d5016e39d85cd0f2a438c4218e4b00225dfc096904708e242d428b85510a721434b1e805b251a13648fc92a91a91062e10c803d228e062c2e68795057e430a0c5c6bb0b821b6ca5396cf09ca11ec23e9219048258fc0c54241927a251c21482d32bd21a1c9e14219807a1aec2e085cd035e086423896850db61b4c36b87950986052c2b68fa70a9616142c8845f0481086601e873b23aa451c2e685670f2a119c42187b50431119e233865510ee1edc6e584f1097d1ede3d4974516fd1ed6278913e8cab0bcc66f446788ce34fc24e8dc10c1f5d146e54567ada600f229cc55108e25e9c3f585b10812161c71844c3aa620eac21f9092897f15ec42f87cd28a612761798b2488d3514c5bf44678abe21da1a4c6db2d090afe87284f112ba086415f8be50c4a2d6a15fc2bf06925d143078bba86932cbc3f88aec857f2d5c3078be08433363c5a38d2d2e8a365a0e8c0c32e7626c20d0d0a72172121c24a9097008e3f0a0c7d155116e05664e1962329bd03be0ac80ee81c704a482090b709e20862028c05101c6121c7da40e3a15612847e04051a12a426c24a8fbe807b00f4028856d0b9a1e6c86184f109ea3722028d2370e76451c8718843031e433c07185c10a8e13fc872803d00a204b415f819f208e0684034808d0a1a1fe41d492131bcd01462c280c300a2135a0c7d2370e76038c01e81690b82145c238847b08fa06548678ef521c65e7c0c782bf09fe074476190a52186142431484f10acd0afe40081c110dd07468678471032a17041b4818b099e) (ReplayFast.packedGroup 6 0x1e0a3d9c3952e591ebe6008bed178e1a645e8412d8f9a04b23bec56120e90b560d3951507e20b52224c4f50892224a3bdc8bf076d1d762a487ca82b7056c2c14759acf22ffa3a8d67916fd1d3eb428be28e9729ac2b08cb48e3f11c43694713acf23472333cbe30aca292211ac66704691b9e2e6884d0aca1b9a383cadb0ac2378a382c85d0da71704a8c44e9af7213a20b6c16d127518ee08e863a8b7316744d6432b871a0caa19ec5ad0b710c8e191833c863b4b6418e435f8f1e0d7a35ac3fd29751a7e1d2871e8cb3154c6eb40678cb2019a1c9c4230725163628b858c85b3155c16c403b8b4e00ea348c03303b118fe03496988c4b0a2c7a946138842225a302c3a10e75001e31180068b9f0f9c4c645b98b32339a2c5c4091c8d0ace2dc896c845f070411741f9856607e22a7d10b2b7d0a9e1fe82a68a97101c2058409176d152645b83b68a8b166c1f481248a3b16741f3812489a722ec3eb84d283a7105c23885c122aa22dc0ea81d3019204c4b1b92c50d821dec2a744e9913e2ae2263c3fd0f3e09cc0ff83ae89830ba453444a58ac22d8a219c37d04e510b60868d2e86c7050c906433d867a33e41818c70867b0bdc1758ca08163456c1e680b086470c2417982ff18f50c7694c832283630a2c0d841db81321a2c0ed4265a38609945d442b990be09ce8ac8272808b011415c42bdaf561c2cb7142b980861814b544247a0f2091c7e24273a93a1d72138c6c51ed109968e19286809b0fe4a5e403380660134a4b8273009a00cc1fc82b92e6609c4034968304ca5a3c7d5965a84e3392c139827105730134ba84273806609cc026946884e70af401983f9009a5af411d827309025a1423893bf2e662fbcbb382b90d7646ba15cd2d923360004840905710b242d2139c033009a0fe415c86bb0e2e029413984c0857b00cc02694690066013415e86bb0e2e39c405242bd9c960ae602685cd0a9220b2152c7150e2613a4317847108f61a42150c7af0a9509a634f865b0e0a1bba132d2190fd906869018f7c829f15846f2404d80660fe4026828b029e536c0d0833d0d76030c15b87b3009a1b7c0d041db874e0a020d0c5cd006601340d0841b07f2076c306893d0516170411387912cd2245a113c28b23425d7c11387b50381076e2e681db0f2109362e0862483b71bb402641b18456080422683de83434a0c71396b0829f00cc026841b05160fe42e6814f232e471c12691b12216030c0d883df03420c5c0e0892a8343106c126910b051606c4adf83f907be06842a2847103b506c612691b101860a2c20d81b12d6219ba0d0c3df2b7e15e40d0424d8d761e420edc5c1049a03748eb854f0e4249f40ed860c849b17049418e990dd65dc4984854e84030c6411684a483b7475cb60854e837308ac74c41a18b82076c2a28721063a1d6423d8546829f00cc02683f92e564cd437682150e961d44306919704ca1ad4abd41458ac235c2082ca570ac2313a06dc3d3020a0d8a038c5c32cd1013606d804d006608040a2807100d2053cb4c97812ca501c60198145009a08040d080db07f217344628f1503724a3403884710b821aecb4286d30e121b5c26284c7049a10b42b684fd0e9e0eb20a2c04d0402068406d80330b9a051403482a12d325e04134922f05724e64b4242a180d20fe4a86809524b24a34b4782b5293e5afc8c94269809a08ce63282f7183d051601983f90b9a0514b5f8436828b17343c880330866013410081a101b612042388f15015a08cc01485c107f20514b4884b90d1e392431a82b72d0a030c26a877d05421614b16854e846708cc85390770f620bdc63241a18b820682119c4f518c9080672580da829f17041fc950d1d821c1cb47414588e21704263964d2d224c1a06dc0db0b8200cc02682a5029e0fe42e68791118a051478a81b9251a0044039820109e2312a100c0290e161c24b458ef9057105162e68033009a0a940a780db0f2223141fc8f151f8606e40a2928d048e01cc83b41b9883a5434a9883ad086d06869fe90f309c9036e019804d054a053c02682a5046600cc3c5869301b600a413440db809a0a9411980330f161a4c7e190b90052049c0d080db0401068620f950d100e184c52a81a1037108ce8798232855b1be485e42a5809a1a54138c5c11ffe0104913809e840331240dcc2f7182d053eb3f950d014505160938c1f0ca62e3a06dc51d0ca6307a026c0db00660fe40268437083a0f342e084710ff21a2c725977f0faa0a9438384e481b700cc1fc804d086e107406d8145029e01a435d968e829f00cc1fc804d086e107406d85c11e2a4a34039807504e1051601983f90f79036e01983f9009a10dc1e68695028a1fe406d8419083e100c1e5823b029e02348a386bb10023c649ec82b721ca50f426a94eb01661c249de8107032e405441784ab0c7e1cfc0dc84f10b9e1f2ca418dcc829f00cc1fc804d086e0f3434a81450ff2036c20c841f0b9a1edc2bc806f0b820af427e858a828b0804b2040db80660fe40268437083a1fe40a280112efe01c435d80da828b00cc02687f907f210dc20c881d055a053c0a28800903b10dc20c841d24561a523fcc03307f201343dec437083e0cea3dbc09d0402010415c870b0f6e4a248e195368f5f13f43ac427184e21392156d7411cae470c608405b8502016c13c42718502)))) (q (q (ReplayFast.packedGroup 6 0x16bc3bb88bb0f9a54b4651468f82b64afc347855110ce5e7a347c5af2a4e328a07bc4150b3a133414b87410e861b1c07b415b9fbe056a1f8c55316c5056e9e88b5081e303c43cf815a869f16346c5415b82b60d3c1f88b508c3f10542ad859b052e1b1cb2487410e4e1cb4a5881070dfd0fc62e6879506ae187c01984152f360fc42f9c2eb19490fc62cd908d052e1b040c496c686ab008c6d8434f9b72056e0ad8a37083a17ca0adc41d069e0d541f885f302b50b1e20e83952f6a54a20adc68f094a171420a85cd0d5e439414b96490d821cfcb4284e502b615e48e182c722091a3e20e914f229a1724057964324190fc61fb83f1002a0d5a1f8c34f0b9a0fc401384a5082a1a3c357c41509e2439414b86c12d0a2d62347c5c50b9a15ec42e88b7120e1b0427292cd22710fc62be86f316810d561a785cd0f224e742d7835511f62d8a1aac85d116e211c5bb434f883a17cc5bf40158b524df400a81c8846f224c54d40f78b5e549c2d7859d0baa217c8ac82970eca069c1fa836b0eda07ac11b40f18f3e03c407b834f010207642ce920910be1f348ac88610f8e54b417b8adb1b6a333c70483f51e3a53843b6876f0166041c39386a51fd6572c6c4838918cd0d3e20a85af0b3a07641a782970baa1b1442f8ad70f9a3814a358dde869f156c2a98023157d0a1e27a8f732a5903de01981b501ee0a1c1a78ccf197229bc27a8354869f06d401980f7050e564470342879c122b844648de909ea0d3a07bc0330b3a16bc07b828707e21c3442386b114d10fc60118cb2850f16bca9384150b5e1674011952d0eba1b9a07bc0330b3a008c66684150b3a54b401187cb0f9a2b6445b885f0d1d03c62ce879f11c603dc0ec828701e20fd4040920910be1f348ac8f1d0ede02cc35283f12cae2b7c1fa859d2412217c8ac876d0e4e1f34a70810710c21f1c9868da318a63fac1c48d7487e329bc9868cb881e316745708cd511ca370c35d885f0f9a20dc6f484fb021a24d428980b301e10a1e20a87650de216740d381d9050e0fd40409209052e59241b5885f0d8e1b243a086ae850f076420a85c90b3a239490482972c92217439f88410d8213942328de51b6e23344ce839502624ee207bc1d90b5a03dca93855b0aa62b1207bc1d91016020420a8765050e0fc42ce81a724120a5cb24836b10ba217c43486c70e8e1aac40187cd03d6202407b81ba901707642d6880b2a4d23962ad8adc91c700cc47182eb19a5238e01985af082a238c5358cd10d6232d2471c5af2a4e16bc274875d2a591abe8ac81eb0eda188c35748e189e2548a46fc5531a9120862af88208f3f0bcc66f879f02de21ba3cfc2f31a3610bc2e687951a3a0c2468c879f164a5ea4bc4479f881616bc1848d19085e0bfc63e83051cd2575c0ff86c10f3e4ea246ec59b0b3a2cda46cc7cd19123574acc8b3491af32d42af8cac91ab379c5bf93c719a52346668952d16f9233656e857d1b1521163a393f7108a3d7a464cb812a5a3352463c6bb2b2d1a3e34785af0ef223ec36096851b7d216e2d6840507d2166c1c3885a918b16bc20283e90b3655149d084552c72188c4068697116e3b3c38c874506b91a3e2b28e3482f31f340bc41c5820e071207dc0fb24c912de0b4961b096d0dc61e683d3073e0dc212cc259041e5a1a0d8c41722aa22dc4e18a45019204c4a899659036119fe1ca83110cfe1a3cabb865d11d122f6700875b179a0002456c42f115a3552457c55722e106c621081b0851b542c1468118851f0a3cb27486586222192456d77318bd08d621291f1285a08d43c341198232048401547ff8ffe00aa454c747153922962f68a9091431b1447a44c19142130455548a185ea0bb453043638b8a0d8a44fc78f2e652276352877286270ff4189483f8e5e20fa24dc49b0f95226e37d90d0913328bc55281131509225ea6b8ade83e706b420081f2912b166c91d4891873619da104c31102d60ff4104457d8ab616bc20887470a5215f42664529a7ee04e42944827917a1eac8be46ff8ab613ec443885f106e144c43087c710ba2104b24873f0e8650b437f8131104e2674aa6818088770fdc21d48098eca1054b2488090e821d0c187488f8dbe246a443c5ad1c3522061818ca290ff01f41d094b290eb0fe40b58395275921461fc816b072a4e02342c727092d19de20f867719910d5e2e683568a5711942954583ae5a0e8410a4209a2b21f34b38416b83fe1d9c1fe8685051a109418881af2c3e082c104816b02ae56e44288edc892f10943b383fd062206b41ef828d2c3e0e54b39849713a6160c03b91f090d70a443ea485b8ab6049242cc311072e07fc19f96f1287d21563098b8e909b1d1c64b46e987a60f141a1430f861e1ba21c4c139071114a63a38528905f304c6b34829882e38ca412d3f7179d208e2098e32904313bc2bd481d8e32001c44d4807a426119c3cd417588121b320b6c3e70b3a16c420481750baa04940b68b3a871302141c4818481c303842bd421f8706087a400d73714d51fe61d08cc88fdb1b7cb8147d58842499a2dcd2cd0da50b7e11282de8363088c9b28f5282f705f40d8417587ce05ec2dc95550f9605d4611417b8bb60f9c2dc817b2aa91ef61808ba2889f0ebc7fc9092871f0ec4849844f071e40e23dbc5611a911df62d8877c854b1b7c15247b58b86) (q (ReplayFast.packedGroup 6 0x12ac22f876509a6126c0f59159037606f407a800d05d259ac668445f9bce157c6e642c9a1ca104c16482e919a5026e2e680050f2a439422f86910135117e2e6850d105908269e897a90412026e174874a800b170420985b10ece0014b6786db2556032404d84e50a761a440ea93310b5204be7e885b10fae45543e6915910ba0ba4668898f162a04bc65a4159877e083c219841308be17042d88da102b21754bcf8e4b2d0a032436081d50fb622fca6f8db882b321748aa88b702b236e222fd6cf069203246d0979f2ab9083e1df800f0d221a7c5ed42098b8216a41ff81ad0b9a598c0e482090b2a3be43ca84fd0dae433c107813b08be15e2355c59d0b322bba34fc2e917451a3e2cd85991bc11a16572889315f119fe2cd859917d5192e35483f31141165e27a86528a6b5eac36744ef89de0bd41748ba089df2f641768b96886707640198322877f009c66f43898abe13c42e942b987fa0ae42ae405d88120fa42d8859b0aba5e5c59d836b17260a5c42f883500ba1aac8ac80090e52263a1c2c59b0b62105c0d487630aa613ec1b584cd2aba4ec435586a70e821d0c065879c8553166c44984ef291d009e01383851a36003c5d98d0507460fdc154869127a22c942a985b11412217442f915528fa4ad41888cee855316c463e80571a324f4415487cd10be1964b3c8d0f09a634721c2cd1b004e003c5d98cfb1a0a0e142a983891a1d0e161f484090b6206a42cd87630baa151442f883d0f9a45644c788950e4e0e145928433222a31f21c2c37d07fe047ca4c94b1061633bc1df8385053a307c34f8c7c88670ff420485b10b36175428e843310bd0e260199788804f009c66f42998d4e2072013c00f004e29fc14c8bb31a3616c41c48cef06220e5429a885d042114d620c91b50e250e262cd887b2e110cf61d08fd885330fdc14c8bb31a32346c59285b109ea015c2cd85d718fa217442f869122aa1f348ac92b529c245a467781070e4e3e5214ccbb314fe346468d85b109ea015c2cd85d718fa217442f86912c26455441b88291a0a041c95a8d1d2a1e1a1467742478b361664683421191f63412013c00f004e084401985cd10360d5a108c87b0b9a598c104879506ae433c77a85790da24afc34587150e2e33ec35b854b1c96170410780c909fa55742cb85948413171c00286db25560d5c29a90ce804f173419180330d5d003e3cf800f004e337c7ef8cfa82df5b0c1634027801e337c123816f001e009a02ccb2916462c2c02c8b26804f29fc0138209067a08448a38691067a0fdc14c885f1a3a2c942be8cef06220e54a3e8d1a867b156c68742118412084414c885f0f9a0aa61c48b24853315ec27a8b231b863432108c211058d082643c8033041219fc2d78d1c84130fdc00a8b24804f29fc1fb85cd0c96009c2ad81230532346c2cd888710be21843e691590f8e2c9498682091e3a5384a1191690166041c35287272b960cf214cc5cd004e156c2d68d1b05524c3414c464b8066005443c8d1b0c9613d468c464b8af6217c3e682a9071354b463e42a996461124585416f855259e40b7433d99d20e2460c416f8552003c3cf816f19ad0b1e19e8d0e8553003c12382a914e2338c2d78ce102462c643588cd885530aa468d4211858e0842154ca7f0b36173415480270c96221c42f868f0d762c94806839506791a3e2ad85ad164a19fea938c7c8c970844163833d8eb6000468e874719dd0aa61fb80151a3629fc0198879164a34742d786b10533549c63a4247801e1e7c67d42398eb6000407bc7471a5103c6a9184f51aad003e07b82390c965b0c00780f1074e024c78a804b2db103c607882f1184d03de0788a9101ee03c48a38d5d0d2216b459a86b11a9103de0788a9101e203dc6448d5d0f6e11246ab40f781ee1e7c07896791a6d055e59b8b0d00ae2cca07bc0f102ae451c07b82471abd03de8a386911abe2a44378855b1aba03dc59a42479aae2374011423981e21e7c69b415781e2055c5488d5f0f6e16bc11c859b0baa236442f4239966e549c64541578f3e03c469b81238b920fec3b880172d9503c609180f10856464c3cf8157046b0bdc6d8416b90be19620abc16f01e1048e078868f0e1a05ac091803307ee1a440ab8311072a20220abc16b0856453c97080332cda590c215914f0b9a15d4040824714ad048e8ee80d50856453c2e5969d25c200cc1fb87670b9a048c11e969b0aea02044dd81572f3259b41548fd314ad05ae0b783f702d65d8c11a887510a2041c19e42358d22156c215914f25c200cc2e6966d2c8615d47e280850eba2c1a0b5c6910ab610ac8a785cb2d3a4b84019829902de0fdc2e6821110160e540b5887502a608d433f857512ae499411c966f1f8a419cb0290989017166c2ad92e10b9a590c2ba8fc5110e217c3e682f701da3c745bb48098b5a020487285d510be28dca3e8adc867b1c9c3488e051bca13d419e475d9b8621843e3855b1b16379409c8389021a060443f8c688e1b03c40b786c88dff2c3c2248d848de711245bb46c985d60bdc665468f81e21a3c019816f0b9a1abe3cd83568d1f05bc1914355980a30f402b8c4082b74efc38840f181e21e7c7ef868f02b636e42ce83548d1f36e40ad84150d1e00cc357873f121a20ba357c59d18521332347c41502b61a3c95f83a50d5e1cfc7fd882e8d5f) (ReplayFast.packedGroup 6 0x5e9c040874b0b6210241f286cd028a119c15c4007800e5474068c063063e026c06881a90b6204cc0b68409053e1d8c2cd83e90aba1514b8497971c662cec42f837d07220324098915903d622544c7830f05324f3cb90823d1c7e363461986dd05bd0c3e3118b93052e193c38c86970e790a665a0829907762c1214fc0d1026605b418f809b16fa4f3c219816d16fa5c24bcb80c92e4208f42d88409167604c46c5831129920df409283e519a10a665a08b7f08ce2db2099c00700c60c7c04d81330ec236e2099c0d10b620c3c2cd85d510be456442e91552e1206a400380630de20c7c04d841710520a5c2668a4513861cfc32781310266032414f93cf2e4208f41bd8c8f1346358c1f982e705320daa14fd1590f9a0c7c5a8829f19450c3e0038db6853f0c3c78e829f28450dee210822b06f50346031831f01361d841778bff0a7a001c2cd85af0baa21a440a82ef063e026c5ed8ba317263e3417c873f10aa2f3a003c063063e026c003855b03b21ed41d74007a29a16140038063063e026c17780d10b365c242e68d8d0f161ed40ec81610b0d03462cd85b10baa217445b9155083620a42b39370800f4534031831f01360bbc0038bff0f161ed406881d8800f16142cd8063063e026c37882ef058216bc2ea885f22b22fa45d1892f179e0fcca07841106d60a5c26686a70c9e001a0c3d6fd030d0c3e327915922d21c648ac876307ea508c8b481eb1006188c34b830e8b0b14f48a685848c071b7cb424587826e15d482d45859bca16642b097091b15159e4e1895903b2032416793d88a7b0bbc5fe4007800e260229cc4d9159513065b792b5168510f604083af85de5e9c3f58417057108760e084ea80cf058449484d880c70c7c04d8067238a0c7c04d806700c602041ab84e880c70c7c04d85cd00c6388c3cd4063863e026c03386ed05de173421e84812d0a13042ba90c90df60ebc2ba93350dda0b043cd914d29c60584b3b86032b9a577482890c50d7e470483c853d218e432c0318623043910f62bc80a30d2643247e290c504c2159a1d7c31f01361734b96879a86af1bb4b42433b8b5245ac13340678b9a0cec3cc8539219e15e4240831f01360ebc1a58357058210f49669685216a0b5c0339080887b17343cc8539219e10f42bc4539af360bfc3a543af8b9a0cec3cc831f01360b04867857909020ebc11d85390b0e161484045878b9a0cec3cc8357063e026c16b96848b0b4b343d890b48a7317342c28578875f173419d879905de433c2bc844f075e424c2c380c90c3e09741288fcd0a7241c230fc1272aba5e5c20b8c428b0f17342c2c33b0f3210f6725835686770c7c04d841b07ee0cec21e45678df229522a3d29b10bd14ee17f8c0c8a3b1724273407780ee47da286ca5f27ee29ba277c6ff1685136628b875b0002093e4548ade80c3093c9288060898317343244497894a28da150c2a10a8d11261fb87f885df0c7c8e3809a84e3166c2ce8a388137026c00283bf001e29246a0915510ba19642d68517010217542cd8ac2814f09c45f5409b800a026c1df800f014d0a1e3b385c70b2909c65f388931735029e13880a684e713d46c342718892208a053c3f7014e19fc443885f22b209c4132841906220e545fe947d15ee24bc5f48bff0c3e503cbd48ba284e359e405340d18a2e17342ba855b02c239b482d40a7814e156c5f4859901a22fe2132c26517da15f45e442658cb2217445b882517fd029e1fb8bfd0b36221c42f883722b2029c1328311072a51f45d18af72c26125c08387272a1e2fa2132c5170b9a15d42ad816104ca09c45e4813920a109c69868af684cb166c443885f22b2029c8a38ba2814f224c5fc409b877e001404d80a7080e16b428b808115ba166c2ae854510be0df417782e922b229ac91d966b0d4a1c9c79c8a56814f2ab404dc0a7000a0efc00782710136208c17781271046099446390e4813709c4203855b0b5a19fc443885f0f9a20dc1778273228e0a1c5f5809b15dd0a1e1fe96b915f22b8c42d885915d109ce34f827197b6368441140a7800a0efc0078271014e0bcc55640a784e6451c05390e51045029e20386ab110e0bd457a80a717f509ce8a3818b10462f74575930d17a909c600283bf001e13bc26082658826479c8aa885d104619642cd8da105d232da0c7c18f10b9001600281d883b74564269400584e60a1c1df8271000a539c9e890e500660e8c1fb85c10a1a45442a8851d09a61f348ac853b28fa538478e942322d20c4408380b30d4a1c9c26d84d9068a16149ef943d04ca076a29dd52d19a1147601985b11c421f5c3e688d48a1b439420985b11c4245443ed84ab117e0edc3a84273800a0a1c95e85cd04e5126e2cb8b78850f0a1c13842b98b621fac15c84e8867b170419e44498b3610ce2cc8de4867b139477c847b059304ec26d4287877e00cc2d88e2122aa217414391511412166c1758cb68573161c725428780660bac3a54271877e003c13842738f223eaa138c03305d62e8a107d5c32a4d08262248bf883771a1457a415997f62e941438af8825f1ac45f440f587ee0cf2068c27117fd029e1fe83e910be21a40538272813714741be82b8800b00140ec400d89e2159a002c20f08660efc0078159000a082404d81690d223f4420985b103524394164812f03aa176406480d11c96))) (q (ReplayFast.packedGroup 6 0x4862ce8120824f0c7c017800f1745048628b81a522a100be00393d1005d03d66d880571b6d034620483e50b62175409280d10bfe2172068c3e50b62175441a83011b0902be2cd8599196d0256238870480c3591464c402f805e048400385cd00c2025406888d7033e076404c8449015e0d5c3c8409580c2173404a84ab01ea049c0ac87950fd9056600384ab013202bc224412781ea018404a81210b9a1e44224812702b103d604a83f103b20d5c2554095800e01841d281210b624394a8a82bf0f96455404a820f18520fdc07a8677039d083ea9184f500c2001c26f85c30ec2381400387fd0e4e591c376821c812b048415f8061238e02546148c6d03b253fc12e4095a1ca54543e58121057e001c03083a50b9a081c1fb80950f22332204ac00700c2048415f90e52a2a1f2c10383f70f9a0e9466484d309be117c04a80ae840f5e7c38f8db8833b2d8402b8b6482b30bfc5a941278b62015c17f8b4e8243471c01797a517fa2e8c57b959117d22fe42af86df0e9d00be8728061024e106c09085b10baa217442f87cd02b2549c01788d511a20eec1f98285168100be2d8952721ca175442e91550892106c1fb8007074a1e2c33b86f309de130420784df005d056658a90e5024216c42ea885f22b21f3442e9155024e106c1fb800700c20e940ac81d909be33441fa947d1e3a53848b4876f07a60c5405981070e4e1a94b2383450dca08bc1038030805f557406486ed005e51bca9a83d30ffd056603083f7000e0e9495a815919a60eec64b41598b6219dc64b4121a38e2bdc8e38ba3024e0184090952702b216bc07a8c00824f06742d8819f05fe049a0ced1c7033a16bc11e820f04ae2bea107c257041d08f612b8ba6833b06745d1420987e22db20e7c5b12a5a548c3e584f522aa37bc0d9d2b51b0906960688cbe833f2c5415f8ca280c3067c030411facf2377a068c5531969018608f80d100c2001c614979f09be025604a81c11c95068ea938b7c833f536c003419daa4e2bda0a8d1c71745047e074811f0b6243942ea885f0f9a234408f85b121ca175442e80d100c2049c20d8151033a0fcca9386f3050a1d420cec151000e0e8c1fb85b121ca175442f819d28fa2c520ced0e5081e5574064834b08360f4cb1541518836001c1d183f70b6243942ea885f22b221740a89527281e1c9c5a083111fd605b61a0817d036505460038c97062246d40e78cd30ece06ca093cca32a4e2d4208fc0d1023d0486a938209041e16ac3c1411fa38e001ca6d8bda81a30344074d3d1000d034606882bf060a0bfc57e40d1885e0482030c00727a2049c074811f000e01841d1837d02a2034461f41518b6215447e884092b52162c406880f026245543e6819f03aa041c06485db2d9212aa074c00727a2049c2d8800700c20e641d1837d0b9a43942ea8869102a56a437180e9081e1e54aae80e71f99049e0038061074604868e38b1a823f001c03083a303b20e648e3825713b62c6c1828d672cf636e2074c0070746095a03bc13d0b1501862e6824b21d203a4003819d034a04840d190cf1f9a424c030815104c601da074d1c7000e06740d2811f049617348748fcd024e001c074823f206105462108151087605b2093c127047a0dda12ecc6d2f4a154cb3d8d7083670c44b5681b30231092e003819d034a04840d1842904ae0fdc12586ed266a08fc1b782e507a60a4439c95cd238257d212bc5cd0ec24892125c00706225ab43b381b302325ba499a423d90be1f3411e419d800e536c12b824b0aa2471c2e6879b238a067212bc0070842092c2a891c7232617343cd8fcd21262c6c12e85b1024e0d540739796849715448e387612e5a09cc0ce423d847a303a0cec0070b9a1e547e690931ff2095c0ce8131053e092c131908100ef01dc86b429f824e2cec20b840f1869095e00381210532098c12b90d724a241c214cd0fb187d09ceb968272836706cc43542738ec217343ca8fcd000e21942a891c721ca17343ca9093163609742d885d510ba591463542658b9619147a7423daa5a2c1210acd7327ee37a20b6c1d91852154c0a2c2ff1969034617d83051945019e13995231931001e003831f01361734033966301a21f4477a92370ec21e52068c0070d22018c18f809b09b21d8403180070d22136418f809b238a48dc033c0070d22018c18f809b2e5a1ecc1d0821509b1018e18f809b00c61d84003831f0136018c3b385cd00ce1f443d9956a80cf0c7c04d80630b9a48940038063063e160c04d4063800e0ff418f809b05160bbc2e680630d761a4401987730cd2462c8a5910b01a21e5477a87d500ce113a068d57f0516106cb9687b32b020ccc19c832f0eb619bc2c9872502b9018e00383fd063e026c14582ef0b9a1e44a4b80630d2200ccb3180671dea1f52031c5cd063e026c17780070f22525c1fe828b0d22598c77a87d504c901761278aca800f018c18f809b0ec210f400380630de20bbc18f809b058201743b08133149248cc0d485d515be217c3b2841722b20a5c266864f15ba29ac1f9836b0eda07ac353862308d50176031831f01361d8428b800705de292456f80d1155a2b0456e805d14d5034600382ef14922b7c099831f01a2026a099c59b0b322b0a068c5b10baa217445b915508364dc44ac82cf059a4f62003c2ef000e0344031831f0136) (q (ReplayFast.packedGroup 6 0x549c093404f83b216b42a981a2803f00342cc8009004e013c1fd801f0b6203c402b8d570b525b848db829f038e02ec0ec8107022e1c741be839d03ce3612078c3031c09007e08f8bf9023e0024027813f0b32003400f856d059a0e9c39a80e0803f0764bd285ad003d0386b7091b701761c72027c04f0b6203840789745058a3812078c04f0b622df402b8b7681c3009c0788156809f047c013804f04962bda027cbc517825644573400d8012047c013800d0e76013c3788be31a7e372c39794bf21c622ac3c591551b9a3504161404f97c634fc6e48dcb07d613d4198400d801203842cc80270abe13c412985b1001a07dc2cc85b10ba221741fd82df07d6013c68d841b2646256c70582851b150b7e6ae899b03aa0aa69918d5e83ef13c42cc855f0ba2217c8ac800907f6009c154804f1a363814a74939f0d2631a40fb867120d10aa66ae88931aad094e01384f10abe002408f825317fa2f0c02785af0eb1094e013800901c2047c2af8bfd17f22f0c154857f0a86041c9cb40e1804e03842af82de81c3009c16f859909e2038411f85b1024e013c129429b8b32044c14d42e595ce25445e342df9a7e183c5ac42cf804e3572166c2fd171d0a6e2d885470ba90a269b8922c8243382c0908d8a84ab2ffc4128bf284a716c48728b7d1bca5494a29420797862fa45f98af717fa073e08981ce83ab16c402b86530ce5067e005879482cb09541298ff2827f047c5fe40f58b5e0a22045c5531bbd00260048ca301ea067c2d481ad023e022c0ea813f00120b32045c11f033e002407a829b0b8604fc3b385a9035a0a1c27e816506d215b4238866b011602ec04741659b420b3c2d881650712081a167cbd917aa20845e9429b827e00240ec85ad0cb20592103cd9300ae365a0b2cda11eb2367209fc0f5033e16a40d6811f02ca04fc0eac2870db6529c14d413f82ca2174420915501ea00240cf85a9035a07642d6813f0b8e0a1cb6786db09ca13e4064846503aa100c257873f185214920b2c85f22b221748aa80f50012047c2e692250fe2224c5ee8d4119f903d607a8009194503d61678027023e00245ef80f502ca2f6c6d085d5040e210c6db88ab05cd076e0ed94be859f047c00480f502ca0b360ec86591b3d05963788bdf10ba217c8aa88b71b721d945ed81a91c42270c522949129be032406586c10c9e06946d087f70a4205920d2c69b0d961fd44464165a7b2076207ac11f00122f7c07a413f823e00245ed40618612321a004c2ff023e00240308ba30b62102409f844302c9018642e885f22aa45645d185b108120754064802706125b3c6438ccd297e32ca004c2ff023e00245d185b1081202bc0308cd30baa1f6c0d2877b11ad05962d8825705e61fbc1828cb518fa303c64b8599071256c4656413f8612332a030c5b1015e04fa004c2ff023e05a4013885d10be21a48aa88b722b220545d185b1081217646a081d5019a059405780610eda22543118cd3059a20d47678009120d0b36aaa837d22aa4ad464b8cd32c8a31f2030c869102a2174013816519aa31fcaaa883506fa0182161ccff069a3722004c71900110a7e78f8658853713f4419833c8513102c092419f85360a2408f8027053e009c4218db70ffa067a15ccdbb1b465d1469d429f97722f54ba28bdc84bb22ec3eb885f04ba175214dcb5105130a2408f82ff057e2e8a144c2ff162909ce0138d5683a734b469881d31a75098e8aa88b704bb147c5224257804e322203bc37f00ed092eba28bfc847f047c57b4209a41a0c341bf8964829757ac0074127804e2cd208fc445024e082408f950d1b3d047e0a58127041207645b18cb50b5a549c162811f185108268e38127047d069eb078d70824f069ca8682090496049cba28db6849708248e3800f2e8a08f61798d1a8413069ca8691c70595069e01381a703b216b42a986592a4e217c3e694531911069e8e3800f034e2c4c32c8f1f162d069e8e3800f03b2196442f9159297e0bac593414b8296069c11e950d238e08242d7823f193633cca969523082a1f2c27888b7076e363a11fc2ff05e631d2104c2091b4508f60d3814b047a0764b61823f0b1a324211fd52d0f9622dc9fb8d70847b376465c85ad18da549a104ccb905d234220d3cb63029708240a581a70b5e049ca2987cb0f9a22dc42f86591412471c0ec950d047a0edc20a8cfa847b5434bcf41a7804e08dc3e6885f0cb20764a868db8829708240d3859907ce471c007945302261f2c3e787cd116e1fec407885f0fde19640ec814b047a1d942d7840b18723b3c9a885d7120e0df439f864f0aa21bec95784f9100a1a6c11f842306ea0c2c40180ab05861b2c44288890512214c14d87490e320cb211fc2ff05e631ba11ec2f31a3908dea2993c719190826b618237041254345a842098b322dfc2d782090baa217445b81d927ee2d0211bd1c7085e0b2a117c39f2a0d08769fb91490fdd083e0ac8b7e803f13d400f41cf8aa617b20acc747168104f642e885f116e456428693f7046e2a7a093d1c7001d048609e8844805f36ecb3d8d68804f0c7c003802f001e048401393d115ed009e18f800702b204840178005024e009a0acd62121c9049e28b93d10411009e18f802f22a2009a090c31f005e00142d68517001e0484bd29527024d048618f802f000a009c09087011761) (ReplayFast.packedGroup 6 0x2c120ddc457033b019c6cf40bf8162019c2e680bf21ca2df44dc83271bea101c2028d1b100e362a08bc3490f3502c60588067006606ec08b840103e606b42e6922501c310a436e91a501c24cd208bc117016200cc0ec829f16c606740dd8117016200cc0ec829f057e47445f441bb833a045c058803303b20a7c43b419d822e019c058803303b20a7c6cf4117816202fc08b82f323a2346a08bc0bf07c600cc0ec85ad17fa01dc6c5842505e6346c15f8b7d03e60c2470286ed195e06748d240bf80ce36da058c00900ce02c417f8aac81630024535406780ce02fc8e880b100cf045c0138067059e06ec644801f178506ee033967904e506ce004802715262974547801f1481019e0338117a38e02fa033c0670163051c05f4067822e02c4033845717d2007c65a406780ce076408b8bfd0366362c3be8de483675cac05f4067816213d403383fb022e02fc2d6855b0af6217443091550f8e06ccb9b8ba3026e26540f48c971122303a0d9c0b109ea045c2ad857b10c21f1c42e915500ce2ff408b855b0b5a0fec05f8137132a07a46c5889118d102c60338117017e59e405881d917f216c499a972b0e7e0d646c240b1acf202c43478886816359e45fc81370ab616b41fd80bf10ba218405891550f8e22440f48c6480cf045cb3c806709ea06ea033c11702d202fcb3c81b303b206ec99a86ed2e561cfcb4280670cce0ecc57b40678b6207bc1ac8067168507beb9b81ef162906ee70281ef16ed06ce08b80bf2cf216b44dc855b0af6217442f9155108245640dd8137293603242e393350dda1cfc29584ec822f045c8a38117017e06cc10781d8844f0024400420fae5620ca0d9c0092cf22b5c0d98adc841729b417e8a58836716b4004805714d5045e05f8147036659e408b8a4b1452291cac88a3e822f06cc08b85b114d6007c1628a38836702fc004814785160fe420f87670b8e389c99a86ed01ba183449e8227122e0a8c8fa86bd103d047622b8b62817f02fcb3c811d001e048c0a3845703661a445b181ef88ae05a4a9f87d3116a377c27a88170e960eca0d9c0bf023a003c0a38457024626e45b14147817e0474091800f2cf22df4a9f87cd10be381427a814f0af5047608e83bf017e05a404d96791aba166c5e185971aad047608e803303b202fcb3c814705b206cc5f486151a09051e01981d90ab6381427a857b10ba45545fe8d411a35047605f9679028e06cc22b811d003e2fa20d9c4571bbd051eb3c8e0509ea2ff468d84330ca504765d1861518f902fe05f9147017e00cc0a3811d036613d413881d90b5a003c51b85d710be1f340e7d453158106ce08b8147823a02fc00c811d001e54340ec81471a362c940e78d04828f0474b3c80bf0fc60bdc1788c64823b047453f80bf0066076408e809b2cf206cc0a386150387290414f8a4283670474b3c8ad9149604cc2cb414784ae2a3a08ec0bf228e02fc08e8147006607641df829f1a09051e08e81472cf22bdc30a8b76828f047405f803303b216b42cd85c707f259e420f814717f213d42eb846f10be1a943e69159051e3c74a7091690166041c39381b317860e8cac7834304160c5419080312dbe1e1a0d9c29f17d1051e2cd86150116454208ecd1b023a59e40a38af921ca126a0a3c59d0b2e2ff208ed6791c09045eb3c8ad6817f59e40048a7f001229ac1768ad6816321748aa81b28033047408b863b0162006405f411d8f8207bc1e584010386051c0e340b18b92047408b863b031202c20e4c3b5039106862ad81a1061508361078b6c839740ec10681ca865b2e1cb44430faa2a514c65c430b8b5a13c42ac85d285df1d943b18e0a85d31ce4a76802a85cf226416f842c8347068c6dc42df8216043c5a442cd89f620fa161c38d080e1512154c0631ab90a8649f8be885372bdc49f8b5085130a7c5604257853e2afa129c3bf1a125d1468f411980420462125c3ed10be5cfc434423f8b5e167414442178746521208cc3a502321ad2100c4150eca19420fbc399054d079e2d985288347145c417419d84560802070c52301c1055ebc884b6827f13a42b1401587f60052093c3bf19b9018e0b4806281370c7c04d4005863e0012090c5b70ce503861e98216803f16c402b400d8d5a2f8a004c00d196a0024006801f017616c401382570e76334439794bf115622cc871829f107a1e2c65f8a0919a61c7c46b40bb801a332c00f85b10b3200340138cd109ea1e84644408f87da0a6a00fc11f1746003600481212cf20024006801f01c20fec4f58de51bce166c0ea84f10b525b848db80bb1b82071c08b808f0be20bac6824121801a377c006811f17d216c402b8de481e313d46ef40e1801a047c5f4401f801a002408f8be9003e59e4027c5b116c654b4a9387cb0f9a379c13184d303b1007e08f800d17d216c40ce82c51bbd0036004800d003e013c07883fb0ada16a4b7091b7038e02ec08b808f0e7203841da839d08f21e9c25e96790b820a82078c04f003e003400480f1024252fc45588b30f5a54b411f871f0ea10486006801f009e002408f8bfd11a21f2cb3c871f1c1503c62cc8009023e009c16780f1166a54543e596790e3e357a078cae70eaa1ff2027c01f0012047c01381d9009e03c414f83f307f62f0c4cd8385055103c61fd8bfd2646256c090404f83b2013c14f85ad0aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x4745be40af825a05a4057804f0b5e001400790e501aa23ec2ea88870d220514bcd40d590be21a43e688152a7e20ac5a4845716a502be096804f0b5e062c0b48415000a003c06a80af0baa221c0ec81bb0d82241c460881510565e6a0ddc5c9035e4d3423e81a0815f0354bd482eb015d0356005812d02d200140dd85510ab607640e185f52d0a392c4cc84710ed61bbc33180d50b21070e55182f50dcd06ee096804f0b5e062c47d85d50af6166c0c7c4f51bc1062e0c597a9031d068627285a908d20da423d8595076a13f4164418f809e04b4002800f10d2205441588490be5062e027885d116e0014007812d10d2205441588471b3a115c6d9412d831604b4002800f146e063c3488add0d725d143fe8a62831f026c560418b800a062c00496c30d225434096804f001e0566005858d0eb600040ac809b1ae1062e179812d000a02fc007412f839e28e2096c005025a005409781d8825b013c20a8005001e0064096818b03b20bcc2d78aa5297e1ea445585491545062e002812f801e04b414f8019158104b6002801915b9013e002800f0162013c070c457011502ee096885e8163002c705404f80b2013c00280090fc6002c1788c6a809f0bcc027409b8162514a047cd1f08ae3422045c00b1bcd008e0058b7e800b00145d980050046022c04d808f15ee02ec2d7812f0342290205dc00b149a2f1c22b8bec8117008c002808f00121a44019800917d2081c1798af717b6196410b885e804706b40458415024a023c2d480e103b2166c00280232f4e02ea070c08f000a049404d81c317d2115c5e140bb852e1b040e4408f800a2ff2045c0050115019e2d8825c80b3002c56f404f801636e2002c00b00ce00140478059009e31d202cc0590d21023e05a83bf011e1a440ec8009031e115cba28a2a811f0efc04780ba816b002c1298b28800b019c87285b1082635048a887d70fb61f3445f800501c202d40c590e522a2069628b8080816b43948a88d410fae1f3407087db117e16c420987790d8e033ca44864f0eca45640d480090d221d0428c87f71bca0fc44f58f1d22d2508c05a86230f3903860058b672a5a32e40198c6c800b1f3420985b10aa6001434881d9001203342a986910012002c11b8aa080cf008c07081a5024a34141df86f100ce07640ed818f8b622a0447d85c1031d069601180e1082e16a40d685b11a821f6c45f87790d8204940d281bb03b207262e0846918f20cf20ddc5171bca166c0409150834b04946a087db117e455442e84170b621964504818b819a0762070c00b01c20efc68f8d09053e115c3488009150503860058d4122aa21740928de70b62002c3f58a08819b0edc27440cb801616742cc8b6680b30efc592808f1a09008e02c8bf900b2032c34880cd1766008c2cc82eb1735033602c808a81970164045867f00460efc5da829f1759022e0058bfe80b3022c02c8d1880cf105c3b285b1035216642a984fb099a557414b93b10e86032c0d2405980ce022c066869103b2002427a85b10016091c2eb885f0f9a038402c85b1082e091c184810907f616a427a85d710ba228c360887d0192170438f82e3032a0da40e44109877e29d467e845719e5038600483bf2a7e0b1452d40cd80ce13d447784170eca022c1df85b10352091c2eb82d110fa228c42e885f019a032c3619155148a148440284cb01c202ec0928a79053e2a02070c7cd07da59440f5810881770efc593829f1639019e033808b8176571434780bb22a235043ed88bf2b8a455442e84130b62022c37380e1031623ec1db8dd283170edc56440e18cb2156c55f408b8012022c34840bb8016038405d85991bc502ee8a8800b1bc61c1c05d85530d2103866a0915510ba165c27a859d0b3215ec0708691001203a600587ea81c315ec2ad800b158a04945b340679a3a002e074800b01c2009c1fe803300ce19d4007406781c203a43b0806700160bcc1df406780160efc070802700ce00cc8a3818b17b630a48a840e180160384b91800e81c3002c5e181bb043e0384074800b00ce16c420481ef03b21a442339089087e5b4477241ef8812002c15f81ef03e60bfc64541ef8812002c0f781f38b3638cc54841ef81d2002c0f88b3681c3002c0dd80e103de2f0a070c21f001203a401981ad080203840f9421f80160efc17981ba841f1bb4214964a81d303a403384be83df0afc59a41bb80ce002c69b40e980160efc179800b001e019c5ed80e90b3a002c1df80670b2e36c2074c06716a2002c03380e91a6d023e2a9808e83435d14521419d86122fea0b5c5ad053e298c02b8abe803300640044125a28e002205fcaad16a2367c00494530d2202c63e6816a801702c400580bf2e46115c43b819c817f02c405f800b08ae04940ce838d02d20c7c03385cd10ee201c1d590932bca1e6a092c0b10016115c05f819d03b224fc8a397c28017002c5fe81a10162019c6db83e3071a002c5fe8125080e10c440887c725c254c46f281311b16158410f4125824a0686b918d1a824b019c6db8df50ab616b420384330249002e05880671b6e0f8c2e685b1127e05d46fa800b1b1502fe0d080b1017e06ec22b80330289068605880bf03760e342cd80670b9a07642d6855b1372216c14d888705862d049708861164a0c2409887c704ca2ddc0d081e90e9a1d4c09d8b592b4e) (ReplayFast.packedGroup 6 0x562040c0090066002c6364063803e018cbcd808105fe00cc3a54063803e018c002800b0012003c0198553185231b415f821d034e2fa2031c015092e0fc40074061802a125a02cc01515ed015e002869107f218f49044023802a008a00fc015000a002c8728057003e16bc2ea885d10be21a445b87cd102a01641f680632a7e1fa4a2993f701662a5c10a800906d61e9435289132362358a02cc015003e2d8c00a80b0803f015c00a80050016022c00f805903b2018c03085b10f9a1f4c42f88b50af6025427887af2e4e257200fc08b0016003c047801f0571015e00a90e5000a026c2d785d510be21a43e6881501760fb4a9f87e92ca2514c0598057025e0dac3d295990d4a244c53191b11131015e00a90e5013616bc2ea885f0f9a02eca2983ed000a002402b80bf081603d414b824b07161b04baa8c50817f0054872809b0b5e175442f87cd017654fc05f40bb802a2d8c00a809b01631ea45be40a7835e108414583f923620f7c06180bd062e05dc0dc802a81370054005808b0136003c05d92088137022c002805903b2018c03085b10fa622d404a95c1014d0256005881915c1023e04580050016002400783f90136482431e8de8811700540058b671702115c14f800f1475018e348800f0b3a175442f87cd2a7e514ca938a62803f0f8c00a80cb0b5a007c202883a80b3002c4dc805880c31a4400a80cb00160c3a02cc09b1589015e00289050011007e00a800b168a026c6ba401581aa005402c80631786001402c801f0116015c00a82a900b1015e2cd812c803f005402c8063003e451c17f8060803f023c00a805900c6025400f805900c6005404780950b5e2f0402b91471729007e2d7859b002a016403188290d22076400f80d11a8e02c447d40d18b5e166c27a85d70163048442e401f9a6a007c640409580162f1c6ad801f228e3232047c01500b2018c002808f228e02545e28d4b191616642b080d0812b002c1848d5a811f022c00a805900c6356469c8bc51a9613d42b088ef024a354a045c01500b2018c0474015800a0254af5808b002a0f8c02c838d02d219fc05397a701e9029e0058bed08ae300204ac08b002a0f8c02c838d000a02542d7882b2c72203c40986c122b220f447d80b10066029c2e295f08163016404a85af002a20ac409883d11f6076407891ca812b005400583091c0d022e00a8059000a022c49f8104811701642d88015071a0f8caaa880d116e102477280c90b1604c42178063001600142e68799011658e4a6086c10e7e05a41c790932e3a0eaa045c01500b216c41c683e32aaa204c41e88fb0115005604a813d0162016408e845701c235c42be81d9002a2fa204ac13d023a016422b80e1000a02540f883fb00b216a40318169000a17345f48015099203640408575039629cc627413d823a02c402c859b000a0254096c8290209047600280950032016405881d912e2362c0708005012a0fec02c81d90ab607c42d4806302d217342ba937d0992163c0e58a7318d104160ec8019835a006204ac0e1016216bc02c8169023a115c096855b03b21a4400a80951116015c5cd4095820a02c408e8059025a156c34881d90aca05a404a86e71b0a5a14099c1351c5504160708059025a156c348811d01620014a7f8457020902562cd84570b5e13d402b85d7012a329a082c169020a32d417e8dde825b04741f780b1000a0164070836b0d4a19e422b85af196a015c6ef411d823a053c02c411d800a471c5fe80e10162016408e81d9024b16bc02c812110ba23ec0c7857a824317042d4871f0da6065423e83690f7d04760028971105223bc0fd81370b3213d43ec8d6f0f8e53fc0f48c4c81c336dc4248058816302c40708059824a001c5488059035a001408e81d900331b7c00c411f8d2e0d7208ec11d024a0a2208ec12515b9016602c8125000a0b0408e811f028a04841bf830915b2236c462412186122a6a08fc005228e047c0928059023a00140998ad9153604842788ab7238e291cb3d81d90e3e3d1455f4121824a2b642cd914714d2236c02c85af025a047400282c1001604842eb8a47027a00540ec4133a28e01642d784f5044e049402c811d09ea00142d79147025a106c5368a9f07d605ac0ec8015149604cc2eb828510b905ae02c811d024a451c005813d0cb22b0a08ec125023a0c2456b4145800e0c24547411d800a451c08f8125023a049402c85af228e04b40a28ad911b629a42cd81d5148e00540b581d8828b049402c85af228e04b400585cd0f22089c1fd96bd041504b65578aab00ae298208fd1c70365047627a8ad68213471c52040d5a38e001202cc12500b103362c68bce816b10040d68caf0dbe02be14584210f0a4694116817b02ce0ada047c00b1abd013e1159152803317049ec80dd0341003e3488008800b013c002800f003202bc05a85af011e54fc3e6885f042102be00c804f000a003c0578691023e28ac53c9745150102be00c80ae811f033400cc00501aa048c00c804f001e091c08483e3071a023c43c80f4811f013c002800f0016023a06ac0050032013c53f40cd809e2c92057c04f000a002c28b816f009e00140078a2b013629e2027c0af025a0014091804f02d210542d7800f01aa156c0ec84a52a7e1f2c45b80cc81ab02bc09680050246439402785af001e175442f87cd2a7e)) (q (ReplayFast.packedGroup 6 0x53a402782ab29ae001ca36810700ee01848a382fb007501861f78c3300c2313a03bcd8d1bce0cd4635400797fa31a46c580071c15013e4ad8036807732d427d85430aaa00ec65640378006003c04789ed009e02bc01b8077238e145c12a88bb22b2035203bc9ed1c162ff46c585bf084e082201bc3e3001e27b42da80771b1a362c6b894bf11560c1417f9155116e30cc64b8959044a00da057c04f0006023c00789ed0346145c323404f801e000c04789ed291602fc068804f17fe16cc05780d5a97e2fa2057c9ed17fe102c45588b70ef21b0405797c2809f000c00780d101aa013c2da82ff196a52fc18288ab0362303a06ac9ed05fe02d466940d1a916003c4f68bfd1c16013c065c2ff19a1013e210804f006d02fe0078003011e522c5ed81a913da36e420b85b305de27246db88431b3e13ec2cf94bf115622c445b880510721de43bb869b0e821d0c37882c100764a14365834d0aa2221428884530df902be0d68401228a02e405740bb8e421b643ab40b186120bfc665408f8006023c1a940a78e763ea2047c00312e6003a030c72f0b3e0182001c08f001e0feca74800301020bec04d4003814e003c04785170006051c054c0051179029e4ad808e8137001462f4095800a3602047c00f003a07c4004808b85fe02060028cc680cf1b742148223073e122c7f182dd0ea60a443ee85f680c7088cb7b4059800a2fda007c00f00b253dc66f805929ee003c03382ab29ae018c5e18d5f010252346ab40819a92167c32591471911019e02c800f05e653dc69b406380b253dc0078d5c80c35a343b64059801e015e0128027800a02a2012c0051aa9003e222800e803b0014310400f80b22fa402c801d17fe16cc007802700ae169c2a584fb0e5e167ca5f88ab116222dc41c87790d8216ec91085510049016602b8027003a003c18f873b05e63474682872f297e438c45582ff116e098c63e94df2196451436085dd1df1009677c94f10a29007602b801d0049015e0138033800a4d9a013c033004e52340124033a28e00be67d82eb1945009e0128009000a0fec28b895b264622f2012c02f004a009c0078d0528da041c27d85430aaa00ec67f402f804a009c00782f71bbe51b408384fb0c2e150a013d147064500960028d10801f346c179800e80470014689400f9b6e003ca46800a801f346c5fe800f2b8a381200fc0051bb9003e0078db6802b0014700400f8016535c705400b800a37fa004c0051b59001e1c088ea800b00148e38009000e003c013800507fa007c005802f002a008c8ce88bb1049008e02c80158012009c0038005002a00bc005859b003e003c1fe967b00ce46745a0400b803e0024003800f0046002c01280cd005f00240138007000a536c2e6966303ed00960048007001e009c00294db2cf6009415f8d66804b0c4c1ee81f680170024003800529b6002c0ce8bdc80170024003800529b6009400f800f001659ec6c28309005d00960028009004e0a2c00394db07fa002c2e687971dea3bdc3ea4023803e00540118af90012009c0028007001e0054b3d86bb221607dc5a14023802a2be400f8009004e001c00294db002a1734007800b2cf61e5cb198b42803f0024003800f000a009c1fe801f0046467442f80812411008e00f8009000e0014013828b29b600540058afb16aa0d4444a86a50ee60c14584401f80460024003800529b6002c60082bf1b750026002808b2bd6018c03085af004a2384019808f085e002404a80ff0116007c00280570c062eea02bc06100c60094a9687cd0066023c2178009012a134c07f40258066018c03085af004a1ac402b801f1905025603180610b5e00942ce80570116007c414855b2a4e02ea012c06100c616bc02b80090116007c00285cd14ba54b447087cd150e217c36f9685004a2a2202bc08f0012007c34880a7012a015c04d8553151102560588015003e023c045800511ba1a440048a93105215f435d8bc5012a34aa058c0a7011e002400f800b152a026c6b040a7802a007c047808b000a2374348800900162ce451688290afa1aec5738b2b012b442c053408f8012022c00f80950b5e018c058808f017e002c00f80051902549ca9688e12bd6156c3e581d3177102fe15f82ff0177052c5ca408f950a0bfc52e4033803e3572004c01f00160024007803301760fe404780bb0012018c00f800b1ac2020402b40bb801202c604586bb000a002c2e6827481371a442ad8056812b0054005801f000a2ce469d82bf238e2f1a047d3b50471022e03085af003e018c045808f1a8e0b1464188df0d21023e00f85610aa6003c3488a8f058a2972045c063003e0054045808f012a035400581290b9a0b945de8b95119600cc2ba4095811e0054045812900c6167403085af0baa217400f88290d22549c6418c85119617342dc408f8116018c2ce80610b5e007c0028a8f09ea0b141848a5d150a4164084408b80c6018400280090516022c20d823f000a007c8e38bc28117007c03080630b3a16bc2ea885d116e003c9fb808b0012217c3e68015000a583c0478bc106120902047c00508420a2c11f408b9a420c246934063802a007c59a40618016357c00fc01f00c6018407481a50d22076400285cd027e1d2ca9685c108e2392c3e5951901be5e9a031c063003e00240198081001e00241fc8015276a) (q (ReplayFast.packedGroup 6 0x1e3474d85e70aa2116a0f7c0cf03a9075e6ab9147060632220a1c0f70416050c3c681ee828703dc5488d570416048c59a8d5d1a9204340eb87bb2b223a4464486a5028655c20ebc0f703ae03dc0ea81ef952235240918b3503d304a4bb741d79aba357c5488d490aae167c105879303ae08640d785bf02462cd4094810d208253847418e910bbe1f3c352883908b5075e5488d490aae13ec2d9820b026e16ec271852708ca497406481d70fb622fc94f94de819f082c2dd80cf03d21e3c6ab87e509e634fa0f4d7530415033e07b8219041635742dd83b90f76000c59a81e90b6a337c71080cf0fae409c3e680111e3a02cc3f2866083d30ee43dd83bd1abe163469494ff120a052417d8c8883b71e3cba940f7a38e082c6ae8cdf03b654343dd85bf0fca34fc2238d5709e6169489681412a1a337ca4581af2ea61e340ca8d5f0eb6165436280f70a064b6489e411f90861bc46ae8d490e5a1ca42cf83e91336082c17f82f31912337c0f489ed1a52357ca6a8e370c22537ca11864f023d07ae30e8d5e83d3210c0ed81d519be0c143f0818a83b70bcc42141d590860c246ab41c39aae38143978dde8373008c1758080829f06e40d0814f2bee070a0e6ce6d049d06ee70394811b09062e0a48c6882d717f44c3415d80621bda0aac5bd13c50526627872f184d04fe094873b000a410a092c5a50cf5048617382df1659042e2f480a681df4a0495640db870e0e340e940a781b6048c01380ef0bea1d7c10580a681df036c0918027006616a42bc813f01de220c00e40ef8f2a082ca6340dbaa62002c02b80270066036c8e3810b01de0bdc090410bae8a067434c81d481df07ac0f481ba81b7015c00580332bd6036c0f5812503b606ec18683832821036e17582f10102002c02b83ef02ba10740138033039a0fe435d81d101de07f4094801b09fe085c06d81f502aa0aec0a4818b02d602cc085415d804e471c1188033031e54c48e3800b01d200240f78c0682ab0fe4ae3815d0406130a077c15501dd08c609382f30341050e01980c3017a0d8c0a181290461069608681a480675434139856b006509ce942950d006700246fe803284e3514c00f4265872e3aba131c10d1d21097630d846284af12e4349425588fa11d42bb425384a641b4314906084a718b431590a0849713fc09541a3905e068c6d441b78aae06da124c4172de5091e2d98827298105b6188816d296106de1c6810f0a7d0526097812302dd042e08581b7029108fe2dd823e848314c4281423fa4ba0c7427542398b4a0d9cab842378f7e01d42f4422d8bf25c1a115c0dd00ab11341ec83c700aa1a941154115aaa65a2c08a8e2f04923872115c2b72b1108461eb817d067d07a60f481db0d32049a104c57502ae07ce105867c82bb0fe4b124149861a042c19440df8f2a037a069c227031d022e113818f004e007404580d30012084403380328117022c069c02703e5022e113818f0012009c00a8211011608241be82f30046034cbac805881a7108411181492c1249fc1b8831901a6533c3ee815c844f00241c68056844b062c09b816e843f1c4493d8716842f13fca7580db07860ada10ac5b5026e1b52002c0051815084600288ac841700141e74209800a3eb2103c005158d08060028d8283e70014b9741f1800a578a0f7c0052ba907ae0028a7c83d3001468a41db800a33b20eac005167d074e0028d24839f00146b241cb800a2af20e4c0051ad9070e0028d9a8377001468041b9800a2f5a0d9c0051551069e0028a8c834b00146a241a1800a34ca0cfc005153106760028a34831f0014569418b800a294a0bdc005184905de0028c1a82df00145c6416b800a30ba0acc00518c1053e0028b4c829700145984145800a2d7a09ec00518c504be0028b00825b001427b4125800a2c82090c0051bb504760028df8822f169c8b6807080f315a44854017a6b611142bb84450b4e266400b937303be147403c918f038d04261b2951107821dc40c440318ed21dac018405b80b61a4a082c1ff07fa461414693ac81ff1aecb9d40f1874e4724b519469083e181c1e680f103fe0a548a582bd0f2103c600291c90c0e107c3f180f11bf2001468980052e8e005207ad28d0d2903c68a387e32d46472420f860701e202cc0028af316ea37fc6898d5517ee360470083ef1e3a0c342db82010f9503c678c91c881d300145ba40e18d761dca058c0051bfe0014bb04071800607644848070815f02c44408db080e3037c00280af01a2000c0ec879b0f2a1c24038972f01c209dc1d440df800a03a206ac00501c10346002873b079e0182057c00501be03540cd80f1228e1cec1e780af2286450400480d1094644fa057c0df01aa451c00181d90f361e540cf83a90126023413580af0dba10a416e83d305220ba206ad14701e2035400283cf0e763f2473c90d281e300141e7873b21c6000c0ec81170f29037e00280df01d31cec1e790e281c31cec1e7908e81bf001400181d90e760f3c0cf972f211d03662e18429128e0b7414982d281ab00146c880d185fe32a205fc005081902be00295e0811f00146e34077800a0b6a030d0bf01e63f2201dc00329260762007c0330011000e9e8800f000600ec20d946d250a0664509403b800e00ec8a3804f85fe322201dc0071a6d00de2df8580800f00dc00783fb0006) (ReplayFast.packedGroup 6 0x72623f80be838f1aec26a40c98b6a04dc8aa88412936149c0648490801b00345c7413f838e04fc17b8c14838f04fc61e411f83364a1408f839d00120c1404d411f838e026c041811e838f009c1d441c589021162096c481025900de24f8036837b128401b4089811200da0d8c4f3006d06a624c8036834f155401b41a5892a00da0cfc493006d0676247803682ff123401b417b891200da0bcc487006d05de242803682eb120c01b416d894e00da08ac23b022904161d2810481b31b7406c40fb81f62262078c48d01e104661cc816c8037006c08c416f87920842078c24303b9036e06d80f0828b167c2d1814482b350f405f414b85160fe420d83de810f021c01b40c5818a1bc444b946d020e048c2d3814b250a451c7ed946d0092169ca6b81ad032a049407e85770f7e544411b80dd2e724a6412e84d48297186c0ec92850aa2451c56e8a6b14922b042cf83f30d5213ec47a85430d822a4487a85e900ea0cea062d48d15ad014e320854d1e2a014caa8866d00f619040be814b015a00ac26780c52bbe4cc428084e1068d03160a584cf00f602b406282672549052e320854d0d29052632f81478a6211fa09fc305060e0bc467c412f827e04ba0a1cddf021a2dda09fc703055904f60868d9e825f226c85c41278636571c9db836d0eb5048631c923e823f0bec040410f841604fa084c085013503ee0b4812081f3379c3978d5e81ef213466940f1833e0dfc0d340bf898a01460288036816316ec37693350bd213ac06e935681570654078408f872e078a01bc0ab1b2a00dc1848dc8806f02c45ac80f71b9a023c01b8be30c3a372a01bc0ab1b2a02fc0558d9501622d6401b82f319fd00de0478dcb0d7602ac6ca80f71b9a0b8469f81d1184200dc55c40f1a6b616ec2d381ad01e2042400b40b1816237240558d952f5202fe17f8cac816302ac6ca8781017d02ae04780ab1b9202c4a468b588163372c0558dc901ee373404780f9195a227c5f1835f19fe573c05887d681f302dc6e583f50b4602ac6e480f71b9a023c2dd844717c606f43e591551386573c064972919fd02ae6e580f71b9a065404780f917c606bc2df912d0b4a52e405588ab116e471c67f95bb0a660762055c08f01f22f8c2df80f702462d64a5c85a52b2232b489681af032a03ec0f2852f015503ee04780f917c603dc6e6812316b216fca5c94230d4a03ec8b487270b4a44b40d7819519fe14cc6e280ab2b76522c7f588bb157205e469f40fb8b4a44b409182b1031a03ec26e40f981ee3734ae28cff01f257cc8a38b5881f332b41f986a901f253cc3b740f9811e03dc70f8dcc81ef023c2d29325011e53446e483091b2903c61598016800b00140ce81a70226072a002c005034a052a060d43d2a7902fe1808cac81631f3435d88c31e3902ae3ad8001252a3732031c42100c502a60408083a28e020c05480ab017e0162055c0ab05e2008a041c0ab0162020a054d50d0156020c1fc93b5015202c63c58307023902ae05580b101e204f4013817b228e04bc0b780f72b9e03043eb40f782ee57cc0ac40c18f9a09c205fc00b002a57cc07440b18156051c05840b585ee008a058d14701061e2c01380b081675d140e440b1823a02c417b8126816302c407440ab8fc6026a041c0bf0106525c0114083ae663b24041800b002a0164ae786432e61020e8a380e880ff514c8cf845c80d3169c8fd81c72d1201a40ef400781ee033c105884300fe001c3978add00e22df41828c69047a514c3e6880f0f960f8c4f68e0b0b6e06c44ef8d8a800f082c0038b63022e2b0203fc8430812033c1f1820b071a01fc6f2800716c60bcc68289ed1bce16dc0ba89212c7235c440686c122aa270c06480b52a2632d417c814880ff210c067838d08120f8c0d4820b0e5e1cac398810f142a0bcc68d89ed05de382c2db80b31b160c34a219075026a05fc1ac87d70fb2141428380f900fe020c3a287b90fee02ac34e85408167033c397884305e6346c17f830519a21f8463440079bca001c3dd811f1582033c10585a3234e1f2c8aa80b310861e3c0608de70286341422382192886270c6b880c929fe0a920a1c0c11bce082c0678de5000e1eec08f8ac10166210c2d191a70f964554ae784470431030610580cf1bca001c3dd811f1582050c059cc211bce27b443b4007819e379410581d51bce001c5b180b31086308410e8ac11ae2522c30e8218816737940038b630b4607546f380cf041602cc2238ac104920862003c1d50416001ca468842800f033c0038ac11bce082c2d2840b071a24fc10e8921043235c440885bf24ee108c3e3916b0aa248341c98131018207140c141d5a9a2082a0a1d6791085047e1dc820a8167033c6f2820b088e086405987bb0ad653ba059c00716c6168c08f87d70f9a02ca08fd2b51ae20e7493c40b38fd254540598cb50b4a1fca07bc1db0415033e0a1820b01ee033ca468b350416050c07b878f1a9207a454840f7823e03dc0ea411f8286086408f8b3500e2075654881430416075410c844710862a440ea8219238e19520eac20b028635740ea8843023e2cd40eb8d5f0f12471432a41d787d226dc1798d2919be02d402741d5a91a59e40f58b34828735746a4859f041607540a1821903ae2cd41fa81ef152204a408696b70f9e20e474886a50b4a16ec30e8d5f0ece)))) (q (q (ReplayFast.packedGroup 6 0x80418681de8097009c005820b010600cc052878b00b200540dc841b24de284c1f083c5028a380c3b6403d800e00341d3809a80370474008c3030101001e006856b000e49e4052878d003600440b5875b2382468ca5e914d01ae0f0c8d98191247e506c049886d025e070a008c01b001a001c2b580030066000401e94bd08325a8c00883c306e609bc1118060807b006c0068007014a1e3493c856b03760bdc163919729d2388c01e8197037e3c5201ec03d1c46011616382f7037500f639d81bb060606c485f9085207e0c94644401b801a001c052878d24f215ac0ec92bb0036000400881e3060e06ea008c003276a10641e183f906e60dd445c81910021006e0068007257602943c6856b000605ac3ad93b507f246cc008923f15a246fa008cf150d2a5b5c05f40078ad600340cd85eb07460e9c1ce81d90066279c00081e3060e022439d8fc9000e070a001c00303b1003600d80450ad600f400681170066012c008806080971a5421c808c801b012c00d80450ad6003401e80d7074a014445c827d0a1604fc78a8ed926b10146028943d04fa016c07680e703b6027c268815a80b73f1c05d8fc0809701142b5800d007a0e7c06b800d0036011408b803d0066016c0258061008a00f4006801b00b600cc02580118d2a00449b485a5038d012e343839f0ad627b403182230d42053413c943d0096084c0158625015a46fa025c04b1e29016e340839f0ad6045c019805b00c227b403186130446063498e82790dd211dc7a940619e2a5b5434a405b8d0e1a04018957d03ee041411480f480370114030800d00b60e9408b803d1e2a1a5429a8c5d015a4a8c00d957d00e600aa030c00d00b60e9402281170ad600f477080d90645016e022856b022e003401e81fd00b6035403080d99e2a1a5406c95df0bdd036678a8695170e5b5c0e44061807a018401e800d008a15ac0fe805b03d616f4214969080b70e7c111954b00b6197432d848a81ab01142b581d9022e00cc06a83091aae377c6c28b772bee2fe206acdb103fa01142b5800d007a03540f594a900c31b3c0f7806081ab00f406a40d785020a0c45c815881ab06c434a8fc3217204bc0d291cc808b0074013803d008a030610581d0817705fc7e14045807a03b4079804501763c54853817b1d7a425a05dc1db03ba134410f409fa04a0694815404581e600f402286951e2a42e427081bd01c61c42022c00d007a00cc013808b2d6a1a1c136869500ea10e478a928d01b2037a006c03d013615ac05d80c1001a39a470b8e15008a07943e88298808b27b44398c3e801b02ec04d856b008a00f4079800d073206640f28155013e1e2478a80611da640fc072811f22be143c14580e30a9d003606080bb013615ac0ec8117008a00f42a897530bbe3c5434a8c5d25460ff400686bb1e4250f426a400d81e600cc34980e5023e42e408c84fb034a00342208c32818300f404d856b03b202ec182808901820bc418380331f7a0e640c981e51f6603544f68db081ab3f3c5c240c184be09141288fc71f7650a47dc40bb8136045c2b58045007a154405d80c101123f22060cc270176076462788cf16090116022809a813f07a44f692be808b15ac02281e9257e27b40f2873b06220e64b5697ab08fe02362dd86df09c9011639d856b007a00cc1fe80452f564b0404683110732030478a86951e0e02fa046c0e503ca1c6c3c492aa808b15ac14597ab008a064c0c6816f03ee0232022c28b0ad60114046c20f03c9011614583fd03ee243c1ee876913c100f60cb8191033600f4046856b022e035406b97ab01d6011404f961900de4972075c1e9257e27b40f2931d121d035e1a2877f1ffe0d1456882af068652c41e581e50e1e534407240d5807a1cec05d80d5205a5864020811081ab03ac85f40bb83160c144214093a14242c40bc90d2811b026c01ec03d0116009c0cd80d4807b00f42b5808d0b76193201ec56b012602340198141007a16ec06b858903d61bb499a837909c900f601981970322066c04680930ad600f40a0406380c608bc05d941a807b27b404986df0382018c0c480f7007a0a2c07091a50e760f0409386bb04b1062645c85e882834a343304007800e0862088d24f217d00ce019814103ea522c2df91c70ad658ec20e842b027d00ce08881f52916471c0c487890f1e00ca0c4c5e703e905060fa811124f2522c8e389f7006700cc09fc75b058e000417981a2822307d408891c701ca00cc0ec813f25c20504a45966d23ba0624049977903de1cec03041fd90de08d467d413f822207d4a45851703d50396072813e8223471c08886c91a320c0c63e411183ea44b4098950d03b210747ef948b238e1f8c1fc88ff086e0df40888233060e3462088c2f105ee355c618811118cd07d68e381f50106003a0fad1c7037107be0e18309108507ae3ad800103460c240dd41e983d20c1418382fb194107a60f48303061230120f4c53b187907960ec875b0002068c18281e398661d1c63541d3869e382a07bc1d90eb600040d182ff01ed02ce05981d283bf0a7416a41dd83ba426c0bd90aa83bb06940de909483b7402c0d29010823f047c18483051899047e6ce8307186d026e04d830505f602a400440998132047a0ebc3e30c4d05ce7de908702e6412a0eac44b170e1b820e8c73b1f91072e634839b1b15) (q (ReplayFast.packedGroup 6 0x1d69b1847b00ea051a05dcb251a36098c682401795ee3a445fe4005802e0012004c0090009012e0258004816b032400240b387aa0012058c0b1000902ae055800480f301e400240a9818a0012053d38700090296092800480d301a4002409f81de001204dc239000902663048004812b1a0c00240938d660012046d4d70009022e30e80048113146c00240858cc20012041c5e90009020630d800480ff5234002407d940a001203bd753000901ce4f1800480e34c94002406ba9a20012033d4ab0009018e92e800480c346fc002405f8ad2001202bc5bb000901463c48004808b1e3c002403f8bce001201dc5e5000900e62f18004806b177c00240338b4e0012013c5a500090096a5c800480474a14002401daae2001200ad2210009004634980110d19001600a8005006a063a002c015031e009c1048033000a00540c78027003a05a4104401d803a01dc08e972b016900760138169023a01dc00e841f006a000c50983ad01820c0c17b826b00461bb4012403582d2009c0878056804b18340404003804a00e401d80350006048c264803e807700ec01280350006006c04281d900fa048c0988171040e08941cd8172807f0584079904e8077009401a80030ae900e601a80030212006a01ac025002a0094019c02707f606b42d493970ee2092c105873b1dda4a2a012c5a7004a00ec06240258b4e021c30d8025010a05a4a3681070b4e535c09181d902c200cc3ad92210aa200040f181cd0c0a414c0ec81e3074205a40e6837d0432033c2da8b9900ce105c07c4033a8da05a40918fdb009200cc095807d14261a5420d977e8067535c012875b24f20004b968044804b021c0428fdb28da01241fd8123083253642b481d9086e05a41cd83950e76062c9478b8f026e414a00bc5a50156186c00b401f89f6155c2fd400d8aae168408684fb0b6604dc20b81fb2de62e2455a87d70fb21d043e688370f8e1eac49a85130302149c314803902f607143d187328017105c10a40098ade15a400d8009228e21c455640098ad215bca68801b03b200240058aad05fe29ac170803480172b7c00d8a490a722ab41798a7f07760c1452b40098ade15445608a3715ba2a4408988a4800b009c06f80330012002c0ec8005003e000c074800d004e00fc0288024807f009c0a781ce803f002401f857500bd001620f878b1cfa007c0049323014a0fec002809901a1007e0048571003e017e01381f2803f00240ec81a7003d00161058575000a00fe0ab818e8013002c0139679294e00fc0c780710011014600f8065012900fe105873b044e05a4431908e806700cca988027007e08240c74033acf200fc0c78027014e00cc1d5857502ae082c887403f804e59e4038800d001600260a280e90116082c0048455016500de8ef937700230184343811d002200dc31a862f0d0e3a8c00e4037806e18cc3178689000e01ca01bc63500c609dc319803f20ca09b431786310d1217f430c823b010601ac01b8ff51fe2393c2848220806f020c03f8037220a44c472787df22c2258489984e1206a017c0d5834b0cae44dc93e8050810701fc88d8fe921fe393c3ef916112c2447427080e7206501fe03f91191fd2067c889407f80fe00dc0bd912880ff3fb40bb8ff080e74e1c2bc406b9fee00dc89a40678396382c4b88df480c718cc3438063023a18bc9c340638d1206c2030c62f0c664e1a01fd0652bf200fc7f4405d872e0d1202dc1bb0c8d01660d28fc280a3429486780371f9900f609e8b50801f00f4007909b02ea42aa007c1a902fe4252006c00d001e471c00780e9001201640698f75101a4554b9581d9220e063a019c0db006606ca002c73b000a04a4824403da14e425c0bc90b8806b2ab4018c2f314fd006e0c797530f1a2b7c3c7801b225a031456e8a370c3a292200dc18f018a16942dd9221003600d48e381d52ae246fc98987e7045a4a4c92f803109d608ac761403580362b5c53f82ed14d5006e00d803d0b4a4c94910819500a25d4c0ca817d07b60fe42d29325221612a415a8473018602b426885e9006a4ccc9df826900ba3cc47c28f71126e3e740788f5c807b106c145801b007a12a200dc5bb0b4a006c0b0841d1259006e2d293252442006c0628419229a018422586a31e2a07541fc80bd297a10dc52b8361022a016c01a805080c310642d29221035e054c0f681250aee16942308503237e13542fe860a80371694035801b00aa0494080816302be106493b81ed097601048df401b80d60274b44801a80b7052c09281030e4501462dd85a509ce08fc25684d4809716ec2d2835f2e521b7c3c785e10dea037411582390e2a139435b827f029100f637591e30bd100ce06d81cf0706068200dc047237d005600a800d023a0c0c0544015813600340418081001a006c011841b074e284c074800d074e006c00a800b0046106c509803d2b321f2c8aa80330f6a076495a809480670034041803300a1005600d803d001a008c04d94ff00ce005201ec03300b1006e17580a9001b003c004800d011600cc013809b0036002c0f8820b0b9d006e184811d004e019c06f400d804e01c40744007800e15bc2b6800301d2001c2b78027004a001c2b7856d03b2154400f82cd0015001e00680070106006c003800d007a012a028c1450ec6009c0748081003e009402c809500fe) (ReplayFast.packedGroup 6 0x13c179803080870cac150402b80ae00cc01c83ff1dfe00ac05687368057012c00c8397279e046c03a80330056099c1148280801b01d4006804a8083015c00c8095007e076400e842f00962df47058de517fa00cc09b81b700723574010839707fe4f3c1dd8ad500ea0bfc77f811b00f61b040fc8710807f007400c803f16fa02cc065403f8032025400e803f0ae604c40ec804b008200145b1404191a6091c39f8041166a184c24e404181660264027403f96fe382c6f380990656357a00ec019012a0072014c02900ae001c060806309ca1b7cb3e4029804e0654003852d2516095402a401d80ae06d400c804b003a00fc004804100520f443b4910b02ce1a94179926d017501067058de7011e5d146af403f803a00640258007032a00a456f8e0b011e357c1958de68053006402580070052023c1798031184229fc35d80ff2eb2031452440318096337cbac86bb01fe03145e140298052102c02580190002001c56e83271aba0e5c17980508053006402585a30d7603fc0628bfd05e65d6468d401d803a0bfc00c800719a229ac6108c8900ee012c1dd8150803b0bfc6694019800200a45a0801900ae00740048001009635c408682f31b1633bcba28e9105162274694401d8002001c54e8057004a10bc014803100ae021c010804b032a001c01386bb01fe007426a836925d6499433280592b360eac034403180de00040038a9d00ae00940148031003b015c013803b010e0184042801d008e1c2c02c4031810e0654003832d004e3854945852d018100a600091470031003605c802b0019006617f8c96801b3b84025400180ae000402280728003001c0008db7155a01ac6dc800d16a216341fa81d91b3e00f4b5b87cb0f9e455445b87c728862f6c0138057035e104401c80810aa206540438041030e01fa006c057000201ac6dc8007155a36dc019800d1a6e367c1ff96ef1dfe076404080ab00323be40998bda801b1a646cf4001800e000456e8ac1001a28dc8a38870801b001c02582ff00ca29ac54881ff0d765654018400180d6015c1c38001080a0d2c003800d006600e40408551010e00a46f38de507d21f244db810717d24f3c02183ab1f7900a602b8087006600e42a88387080a075c8a380291aba33449e783e500d900a61c3840503ae0fa42cf87c908aa041c9e780ce801b000403c802700ae021c8048387080a0d2c00380390aa24e84014880f007e00345b182ff184232d42638d48801b015c01c8551010e0e1c80493a110221f1c0c2813502621014003834b0052262c34c8af7166a078400682ca807f379c4c58b7e80030d2c00381d9007e1d6c2c681d30a7200041f483870272017c10688af1bcd017e02b81d9000e0d2c01f853902720e1c0e9858d006600e42a88f8d10221f1c0c181071bce4f3c16c8d5e80b3017c0ca8e150a620162048c059247e003a03fc775021500fe003803e801b015c90683cd01c2012a005c00b001901ee651807785e631f203ac68b009501be010802280cf008c029c05f0181012e029806700fe012a033c06700260a62033c0530dbe015c9e186bb2806029a029c0bd002639a2015c097012200aa028cd8b1a360a9c6ae402995ba215c014401b800e006a024c04927c2031a020c53700e9007e27d85a1003e04343008db6807f019c0288092805b050c56b40299bca1f145be4021800e15da009c23b00ae008401492f9004e004c25680388027001c0ca80210052004c02b8027007208ec0168577287a3864298402d80de0352014c02100ae009c11d84d7005201bc02080d3096a00e2014c029002608ec066897a805308ec01380a70042015c32f862f284a00e2010c23b0106001c01480a727320082014c23b00ee020c01180290e12095a014c02300c608ec003802d002600a2016c0270c7e048426d402180c6009c26b863f017d004e11d809d00f601540138057007208ec04e807b00260354336803f27fa009c25695a50a620322009c23b013a19b4050931706b64ff42108057004e029c352884b0072004c236803b004201140a584350fce0572010c02700ae00ec11d809d00f6028433680a727fa4bcc99a802102761e4a010c23b004e015c04e80a10cda00fc01c8007014e1a94425801308da02941d893fd262e1f440298531117212d40518501243e094c3f386f1111e04b40168831237a07147df82612135004e05386bd0c6e17f4352884b004e135c11d809d0cda028401f93fd00f64c5c1ad80530842001c06b8021002638b4ad280a501fa031c9cb825b0761035e11d8007014e1a94425802709ae0274336803f00f65a64ad28241014900fe01f9427285618bc05340a18476027405092f90476028404e866d014e18bca128022814308ec029905f004e027403d80d509ae01040038023096a028206ac4b10435034e00380a080a7027402980cc813b027403140d1973e229a066c0a7109e0182064c8b900c60b5c04140a382ca419204fcbf3019a2ffa04ed0f3010501b608387c880d3011c04e806d014650f413d404380d2010c4c4926926c50026004802480cf019c02886db0966027a003c0070045030601b805980c6020c06090b900b2473201bc077006e020a060c0c1033a05b485540c581120072061c0b50f9503067e3817f1f8102f60228076807f197c01f8e4925f2029a008c65b0021))) (q (ReplayFast.packedGroup 4 0x15440018005149200245ed8001000a2fe48a387bc801313ec091808d17fa2ffc16c81e7178645345e7400383b2002427d8551026e02d43e1802f00065bec9cb402f8002451c05740098002001c0048aad15ae451c1808a6a8023020c0089299012100660108007004e00642989511016259f4029402b80ae00040138793007500a603c8195004e14cc01140258d4a029a00ec00100b500660138286801b012c6324009800e02a2000c009017a00046b3802500ae002405e8d9f00d636e46db801d003200cc01c804b03b2008416c8d3707fe4f3c04c839706223bfc08d8bdb066e00340174025803200cc014401d817a00240038aac8033002405e8007155a002405e8b51017a00246db8057004a002405e803d0002002405e8d67003a015ca7087cf1072001c00480bd0032012c2a885a31d22023c35280491b3e328c05b8e431c82406c01a845a803b53843e58001001202f40358d67000e0064188804b072e0994a8f8727296201741e082051b72328c8da80b717b602248004019825203ec39d88432085002602b8019003a002401380250052008200ec01d004e0064014c057010200e4a988028803b007400c80950096076401f804100562dfc57b804305e62cd41dd8b248057015c020803f03b2006404a80330072008401580431abe) (q (ReplayFast.packedGroup 3 0x2bdcb7795c5168253fc592400b8036076401185510026003c0058de71c16004627d80b500f9002e005808b1bc9003e5fe8b8f013e56440268ba2801b00045fc8ddf16ee002c7034009800201e4003801322ee0024016800d16ee00747028e91009a1a9404d4009a38e01e400982f71a360b1c5928c1f2b22013463e40058002008c0018195004200140d791c7005214c49708010800b008c0108195000e00142989511018200dcb3e824d008e003a002c0011da606c456b802d010e3a040688e148007000c0408195035a001401185312a2200640159397141e019a001c0010006451c6ef83031969000e0ec8007002a) (ReplayFast.packedGroup 2 0x270002000c002807903b2002400391c703f9001e0008023000e15440058ad717f2377c5bb8db109f6030cb5c400b8046001c2a8800b06122d42005c00b001a2fa4086801f002e1144012400d8612367c0088db680170c245564009800a01e40ec80130006006c0388009001a002c5b18b7f160a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36229 : (runProg 6 (evenMask 217) (s36229,get4 s36229 0) p36229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h64 h80 h88 h102 h103 h104 h106 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s36229 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,(R (R Z6902 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z921,(R (R Z4684 u60 60) u124 124),Z921,Z921⟩,⟨(R u93 Z1534 93),(R Z5312 u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z148 8),Z3816,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u8 Z148 8)⟩,⟨(R Z1040 u88 88),(R Z4977 u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1818,Z5432,Z1818,Z1818⟩,⟨Z2661,(R (R Z6174 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4178 u60 60) u124 124),Z7590,(R u65 Z447 65)⟩,⟨(R u24 Z1216 24),Z5083,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2128 109),(R Z5567 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u24 Z2856 24),Z6366,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z587 u16 16),Z4402,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1415,(R Z5192 u126 126),Z1415,Z1415⟩,⟨(R u45 Z2312 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3258,(R Z6620 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R (R Z7068 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z962,(R (R Z4728 u60 60) u124 124),Z962,Z962⟩,⟨(R u93 Z1590 93),Z5339,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z5988,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z191,Z3855,(R (R Z7450 u16 16) u80 80),Z191⟩,⟨(R u24 Z1107 24),Z5001,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1834,Z5460,Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z499,(R Z4228 u106 106),Z7748,Z499⟩,⟨Z1321,Z5110,Z1321,Z1321⟩,⟨Z2205,Z5587,Z2205,Z2205⟩,⟨(R u113 Z2934 113),(R Z6418 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4460 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1450,Z5218,Z1450,Z1450⟩,⟨(R u45 Z2336 45),(R (R Z5736 u106 106) u126 126),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3325,Z6680,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R (R Z7195 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z992,Z4924,Z992,Z992⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5371 u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3886,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u102 Z291 102)⟩,⟨Z1148,(R (R (R Z5039 u60 60) u106 106) u124 124),Z1148,Z1148⟩,⟨(R Z1865 u104 104),(R Z5497 u126 126),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2787,(R (R Z6305 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z539,Z4254,(R Z7831 u64 64),Z539⟩,⟨Z1355,(R (R Z5135 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2234,Z5616,Z2234,Z2234⟩,⟨Z3011,Z6520,Z3011,Z3011⟩⟩,⟨⟨Z715,Z4531,Z715,Z715⟩,⟨(R u93 Z1484 93),Z5243,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3430,(R (R Z6784 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R (R Z7401 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u24 Z1008 24),Z4955,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u102 Z1751 102),(R Z5410 u126 126),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2605 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4110 u60 60) u124 124),(R (R Z7486 u16 16) u80 80),(R Z347 u72 72)⟩,⟨(R Z1198 u88 88),(R Z5056 u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2022 103),(R Z5519 u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2827 103),(R (R Z6330 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z561,(R Z4342 u106 106),Z561,Z561⟩,⟨Z1394,(R Z5174 u106 106),Z1394,Z1394⟩,⟨Z2255,(R Z5652 u126 126),Z2255,Z2255⟩,⟨Z3051,(R Z6572 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z776,(R Z4584 u126 126),Z776,Z776⟩,⟨Z1500,(R Z5270 u106 106),Z1500,Z1500⟩,⟨(R Z2482 u104 104),(R (R Z5848 u106 106) u126 126),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3489,(R Z6817 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R (R Z6936 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z926,(R (R Z4700 u60 60) u124 124),Z926,Z926⟩,⟨(R u29 Z1556 29),Z5321,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),(R Z5871 u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3822,(R (R Z7438 u16 16) u80 80),(R u8 Z160 8)⟩,⟨Z1065,(R Z4984 u106 106),Z1065,Z1065⟩,⟨Z1822,(R (R Z5440 u60 60) u124 124),Z1822,Z1822⟩,⟨Z2670,Z6192,Z2670,Z2670⟩⟩,⟨⟨Z465,Z4188,(R Z7622 u64 64),Z465⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5087,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2150,(R Z5571 u106 106),Z2150,Z2150⟩,⟨Z2871,Z6380,Z2871,Z2871⟩⟩,⟨⟨Z593,(R Z4416 u126 126),Z593,Z593⟩,⟨Z1421,Z5198,Z1421,Z1421⟩,⟨(R u109 Z2317 109),Z5704,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3298,(R (R Z6628 u64 64) u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R (R Z7075 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z970,Z4904,Z970,Z970⟩,⟨(R u93 Z1594 93),Z5352,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),(R Z5998 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R (R Z7454 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1127,Z5007,Z1127,Z1127⟩,⟨Z1838,Z5468,Z1838,Z1838⟩,⟨Z2749,Z6260,Z2749,Z2749⟩⟩,⟨⟨(R Z508 u106 106),Z4232,(R Z7769 u104 104),(R Z508 u106 106)⟩,⟨Z1328,Z5114,Z1328,Z1328⟩,⟨Z2212,(R (R Z5595 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2952,Z6428,Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4475,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1461 u124 124),Z5223,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z5742,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3331,(R Z6708 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,Z7275,(R u65 Z66 65)⟩,⟨(R u24 Z996 24),(R (R Z4934 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5378,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z6050,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z4062,(R (R Z7470 u16 16) u80 80),Z300⟩,⟨(R u24 Z1158 24),Z5043,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1870 u104 104),Z5502,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2805,(R (R Z6310 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z544,(R (R Z4302 u60 60) u124 124),Z544,Z544⟩,⟨Z1359,(R Z5141 u106 106),Z1359,Z1359⟩,⟨Z2238,(R (R (R Z5635 u60 60) u106 106) u124 124),Z2238,Z2238⟩,⟨(R Z3023 u60 60),Z6536,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4541 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1488 93),(R Z5251 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5783 u60 60) u124 124),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3437,(R (R Z6790 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R (R Z7405 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1019,Z4962,Z1019,Z1019⟩,⟨(R Z1787 u39 39),(R (R (R Z5415 u60 60) u124 124) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2615 113),Z6130,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4116 u126 126),Z7495,(R u8 Z360 8)⟩,⟨(R u24 Z1203 24),Z5061,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z5525 u106 106),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨Z2831,(R (R Z6337 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z565,(R (R Z4358 u60 60) u124 124),Z565,Z565⟩,⟨Z1402,Z5178,Z1402,Z1402⟩,⟨Z2273,(R Z5661 u126 126),Z2273,Z2273⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6580,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4659 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1504 29),(R (R (R Z5295 u60 60) u106 106) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z5852 u106 106) u126 126),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3496,(R Z6840 u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R (R Z6940 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z933,(R Z4714 u126 126),Z933,Z933⟩,⟨(R u29 Z1566 29),(R Z5325 u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),Z5964,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z177,Z3830,(R (R Z7442 u16 16) u80 80),Z177⟩,⟨(R u93 Z1082 93),(R (R Z4988 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,(R Z5447 u106 106),Z1826,Z1826⟩,⟨(R Z2678 u124 124),Z6212,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z476,Z4203,(R Z7722 u64 64),Z476⟩,⟨(R u93 Z1281 93),Z5091,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,Z5577,Z2157,Z2157⟩,⟨(R (R Z2889 u88 88) u104 104),Z6392,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z600,Z4427,Z600,Z600⟩,⟨Z1430,Z5207,Z1430,Z1430⟩,⟨(R u109 Z2323 109),Z5712,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3311 u124 124) u126 126),Z6640,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨Z983,Z4911,Z983,Z983⟩,⟨(R (R Z1629 u16 16) u64 64),Z5359,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),Z6008,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z244 u101 101),Z3876,(R (R Z7458 u16 16) u80 80),(R Z244 u101 101)⟩,⟨Z1139,Z5011,Z1139,Z1139⟩,⟨Z1848,(R Z5488 u106 106),Z1848,Z1848⟩,⟨(R u102 Z2763 102),Z6276,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z512,(R (R Z4242 u60 60) u124 124),(R Z7798 u104 104),Z512⟩,⟨Z1336,Z5122,Z1336,Z1336⟩,⟨Z2220,Z5602,Z2220,Z2220⟩,⟨Z2966,Z6444,Z2966,Z2966⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4498,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1465 u124 124),Z5230,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2386 45),(R (R Z5747 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,(R (R Z6733 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R (R Z7300 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u24 Z1000 24),Z4946,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1712,(R (R Z5401 u106 106) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2587 49),(R Z6070 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z317,Z4075,(R (R Z7475 u16 16) u80 80),Z317⟩,⟨Z1190,Z5047,Z1190,Z1190⟩,⟨(R u102 Z1969 102),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2815,(R (R Z6316 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z548,Z4316,Z548,Z548⟩,⟨Z1370,(R (R Z5145 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2242,(R (R Z5640 u60 60) u124 124),Z2242,Z2242⟩,⟨Z3042,Z6544,Z3042,Z3042⟩⟩,⟨⟨(R Z746 u16 16),(R Z4547 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1492 93),Z5257,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2456 u64 64),(R Z5838 u106 106),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3456,Z6795,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z1029,Z4966,Z1029,Z1029⟩,⟨(R u103 Z1796 103),Z5420,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2647,(R Z6140 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4124,Z7522,(R u24 (R u8 Z369 8) 24)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5067,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u8 Z2048 8),Z5531,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2840,(R (R Z6344 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z573,(R Z4364 u126 126),Z573,Z573⟩,⟨Z1407,Z5182,Z1407,Z1407⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R (R Z5690 u60 60) u106 106) u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3183,Z6596,Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4664 u60 60) u106 106) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),Z5299,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),(R Z5858 u126 126),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3505,(R Z6856 u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R (R Z6944 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z957,(R (R (R Z4723 u60 60) u124 124) u126 126),Z957,Z957⟩,⟨(R u93 Z1580 93),(R Z5333 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,Z5974,Z2522,Z2522⟩⟩,⟨⟨Z187,Z3848,(R (R Z7446 u16 16) u80 80),Z187⟩,⟨Z1095,Z4997,Z1095,Z1095⟩,⟨Z1830,(R Z5452 u126 126),Z1830,Z1830⟩,⟨(R u49 Z2688 49),Z6228,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z488,Z4211,(R Z7741 u104 104),Z488⟩,⟨(R u93 Z1293 93),Z5102,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2192,(R (R Z5581 u60 60) u124 124),Z2192,Z2192⟩,⟨(R u49 Z2895 49),Z6410,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z607,Z4446,Z607,Z607⟩,⟨Z1442,Z5212,Z1442,Z1442⟩,⟨(R u45 Z2330 45),(R Z5732 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3315 u124 124),Z6660,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R (R Z7173 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z988,(R Z4919 u126 126),Z988,Z988⟩,⟨(R Z1654 u88 88),Z5367,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2554 113),Z6024,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z281,Z3881,(R (R (R Z7462 u16 16) u80 80) u104 104),Z281⟩,⟨(R Z1144 u88 88),(R (R Z5018 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1858,(R Z5493 u106 106),Z1858,Z1858⟩,⟨Z2773,(R (R Z6294 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z522,(R Z4247 u126 126),(R (R Z7802 u64 64) u104 104),Z522⟩,⟨Z1348,Z5126,Z1348,Z1348⟩,⟨Z2225,(R Z5606 u126 126),Z2225,Z2225⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6502 u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4506 u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1473 29),Z5236,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3405,(R (R Z6779 u16 16) u80 80),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,Z7323,(R u1 Z91 1)⟩,⟨Z1004,(R Z4950 u126 126),Z1004,Z1004⟩,⟨(R Z1735 u38 38),(R (R Z5405 u60 60) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2591 49),Z6088,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z343,(R Z4095 u106 106),(R (R Z7480 u16 16) u80 80),Z343⟩,⟨Z1194,(R Z5052 u126 126),Z1194,Z1194⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R Z5514 u106 106),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨Z2820,(R (R Z6322 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z556,Z4326,Z556,Z556⟩,⟨Z1383,(R (R Z5154 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2247,(R Z5648 u126 126),Z2247,Z2247⟩,⟨(R Z3047 u124 124),Z6556,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4568,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1496 93),Z5264,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5842 u106 106),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3463,Z6807,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,(R (R Z7416 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z1036 u88 88),(R Z4972 u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1800,Z5426,Z1800,Z1800⟩,⟨(R Z2652 u60 60),Z6152,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z429,Z4138,(R Z7551 u64 64),Z429⟩,⟨(R u24 Z1212 24),(R Z5071 u126 126),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2083,Z5538,Z2083,Z2083⟩,⟨(R u24 Z2847 24),Z6350,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z580,Z4380,Z580,Z580⟩,⟨Z1411,(R Z5188 u126 126),Z1411,Z1411⟩,⟨(R (R Z2294 u106 106) u124 124),Z5694,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3235 u64 64),(R Z6608 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z905,(R Z4671 u106 106),Z905,Z905⟩,⟨(R u93 Z1528 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3559,(R (R Z6862 u64 64) u104 104),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R (R Z6932 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z922,(R Z4688 u126 126),Z922,Z922⟩,⟨Z1553,Z5313,Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R Z5868 u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z152 8),Z3817,(R (R Z7435 u16 16) u80 80),(R u8 Z152 8)⟩,⟨(R Z1041 u88 88),Z4978,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1819,(R Z5436 u106 106),Z1819,Z1819⟩,⟨Z2664,(R (R Z6176 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4179 u60 60) u124 124),(R Z7597 u104 104),(R u65 Z452 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5084,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R Z2133 u106 106),(R Z5568 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u24 Z2859 24),Z6368,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4410 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1416,Z5193,Z1416,Z1416⟩,⟨(R u109 Z2313 109),Z5701,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3260,(R Z6622 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R (R Z7071 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z967,(R Z4730 u126 126),Z967,Z967⟩,⟨(R u93 Z1591 93),Z5342,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2527 49),Z5990,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3857,(R (R Z7451 u16 16) u80 80),(R Z192 u72 72)⟩,⟨(R u24 Z1108 24),Z5002,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1835,(R (R Z5461 u60 60) u124 124),Z1835,Z1835⟩,⟨(R Z2731 u101 101),Z6244,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z502,Z4229,Z7749,Z502⟩,⟨Z1322,Z5111,Z1322,Z1322⟩,⟨Z2209,Z5588,Z2209,Z2209⟩,⟨(R u113 Z2939 113),(R Z6420 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4469,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1451,(R (R Z5219 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u45 Z2339 45),(R Z5737 u106 106),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3326,Z6692,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R (R Z7199 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z993,(R Z4930 u106 106),Z993,Z993⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5372,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,(R (R Z6044 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z3963 u60 60) u124 124),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u102 Z292 102)⟩,⟨(R u24 Z1152 24),(R (R Z5040 u106 106) u126 126),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z1866 u104 104),Z5498,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2789,(R (R Z6306 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨Z541,Z4270,(R Z7841 u64 64),Z541⟩,⟨Z1356,(R Z5136 u126 126),Z1356,Z1356⟩,⟨Z2235,(R Z5632 u106 106),Z2235,Z2235⟩,⟨Z3016,Z6524,Z3016,Z3016⟩⟩,⟨⟨(R Z718 u80 80),Z4534,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),(R Z5773 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3432,(R (R (R Z6785 u16 16) u80 80) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R (R Z7402 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1009,(R Z4959 u106 106),Z1009,Z1009⟩,⟨(R Z1762 u106 106),Z5411,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2612 113),Z6114,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4111 u60 60) u124 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u8 Z354 8)⟩,⟨(R Z1199 u88 88),Z5057,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2023 103),Z5520,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2828,(R (R Z6332 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z562,(R Z4343 u106 106),Z562,Z562⟩,⟨Z1395,(R (R (R Z5175 u60 60) u106 106) u124 124),Z1395,Z1395⟩,⟨Z2257,(R Z5656 u106 106),Z2257,Z2257⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6574,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z830,Z4588,Z830,Z830⟩,⟨(R u29 Z1501 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z5849 u106 106),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3491,Z6833,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R (R Z6937 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z927,(R (R Z4710 u60 60) u124 124),Z927,Z927⟩,⟨(R u29 Z1557 29),Z5322,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z165,Z3823,(R (R Z7439 u16 16) u80 80),Z165⟩,⟨(R u93 Z1070 93),Z4985,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1823,(R Z5441 u126 126),Z1823,Z1823⟩,⟨Z2673,Z6196,Z2673,Z2673⟩⟩,⟨⟨Z471,Z4194,Z7690,Z471⟩,⟨Z1254,Z5088,Z1254,Z1254⟩,⟨Z2151,Z5572,Z2151,Z2151⟩,⟨Z2877,Z6384,Z2877,Z2877⟩⟩,⟨⟨Z594,Z4420,Z594,Z594⟩,⟨Z1424,Z5202,Z1424,Z1424⟩,⟨(R u109 Z2318 109),(R (R (R Z5705 u60 60) u124 124) u126 126),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3299,Z6630,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R (R Z7076 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z979,Z4907,Z979,Z979⟩,⟨(R u93 Z1595 93),Z5353,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),(R Z6000 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3873,(R (R Z7455 u16 16) u80 80),(R u1 Z213 1)⟩,⟨Z1128,Z5008,Z1128,Z1128⟩,⟨Z1840,Z5469,Z1840,Z1840⟩,⟨Z2752,(R Z6262 u104 104),Z2752,Z2752⟩⟩,⟨⟨(R Z509 u106 106),Z4234,(R (R Z7775 u64 64) u104 104),(R Z509 u106 106)⟩,⟨Z1330,Z5115,Z1330,Z1330⟩,⟨Z2214,(R Z5596 u126 126),Z2214,Z2214⟩,⟨Z2956,Z6432,Z2956,Z2956⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4476,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1462 u124 124),Z5224,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2382,Z5743,Z2382,Z2382⟩,⟨Z3333,(R Z6712 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,(R (R Z7296 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z997,(R Z4935 u126 126),Z997,Z997⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5379 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z6052,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z302 8),Z4070,(R (R Z7471 u16 16) u80 80),(R u8 Z302 8)⟩,⟨Z1161,(R (R Z5044 u60 60) u124 124),Z1161,Z1161⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5503 u60 60) u124 124),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2810 u39 39),(R (R Z6312 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z545,(R (R Z4304 u60 60) u124 124),Z545,Z545⟩,⟨Z1360,Z5142,Z1360,Z1360⟩,⟨Z2239,(R (R Z5636 u106 106) u126 126),Z2239,Z2239⟩,⟨Z3037,(R Z6538 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z722,(R (R Z4542 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1489 93),Z5252,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),(R (R (R Z5786 u60 60) u124 124) u126 126),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3451,(R (R Z6791 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R (R Z7406 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1023,(R (R Z4963 u60 60) u124 124),Z1023,Z1023⟩,⟨(R Z1788 u39 39),(R (R Z5416 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),Z6132,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4118,(R Z7500 u64 64),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5062,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5526,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R u103 Z2832 103),(R (R Z6338 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z567,(R (R Z4359 u60 60) u124 124),Z567,Z567⟩,⟨Z1404,Z5179,Z1404,Z1404⟩,⟨Z2275,(R (R Z5669 u60 60) u124 124),Z2275,Z2275⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6584,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4661 u60 60) u106 106) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z5296 u106 106) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),Z5853,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3498,Z6841,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R (R Z6941 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z934,(R Z4716 u126 126),Z934,Z934⟩,⟨(R u29 Z1567 29),Z5326,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),Z5968,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z181,Z3843,(R (R (R Z7443 u16 16) u64 64) u80 80),Z181⟩,⟨(R u93 Z1083 93),(R Z4989 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,Z5448,Z1827,Z1827⟩,⟨(R Z2679 u124 124),Z6216,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z478,Z4204,(R Z7733 u104 104),Z478⟩,⟨(R u93 Z1286 93),Z5096,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,(R (R Z5578 u60 60) u124 124),Z2158,Z2158⟩,⟨(R (R Z2890 u88 88) u104 104),Z6396,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z601,Z4431,Z601,Z601⟩,⟨(R Z1439 u60 60),Z5208,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2324 109),Z5713,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3312 u124 124) u126 126),Z6644,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R Z7129 u104 104),(R u1 Z39 1)⟩,⟨Z984,Z4915,Z984,Z984⟩,⟨Z1639,(R (R Z5360 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u113 Z2551 113),Z6012,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3878,(R (R Z7459 u16 16) u80 80),Z247⟩,⟨Z1140,(R Z5014 u106 106),Z1140,Z1140⟩,⟨Z1852,(R Z5490 u106 106),Z1852,Z1852⟩,⟨Z2764,Z6280,Z2764,Z2764⟩⟩,⟨⟨Z513,(R (R Z4243 u60 60) u124 124),(R Z7799 u104 104),Z513⟩,⟨Z1344,Z5123,Z1344,Z1344⟩,⟨Z2222,Z5603,Z2222,Z2222⟩,⟨(R Z2968 u60 60),(R Z6448 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4502 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1468 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2394 45),(R Z5748 u126 126),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3352,(R (R Z6764 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R (R Z7304 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u24 Z1001 24),Z4947,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1726,(R Z5402 u106 106),Z1726,Z1726⟩,⟨(R u49 Z2588 49),(R Z6072 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,Z4078,(R (R Z7476 u16 16) u80 80),Z340⟩,⟨Z1191,(R (R Z5048 u60 60) u124 124),Z1191,Z1191⟩,⟨(R u102 Z1970 102),(R (R Z5507 u60 60) u124 124),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u103 Z2816 103),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z550,Z4318,Z550,Z550⟩,⟨Z1376,(R Z5146 u126 126),Z1376,Z1376⟩,⟨Z2243,(R Z5641 u126 126),Z2243,Z2243⟩,⟨Z3043,Z6546,Z3043,Z3043⟩⟩,⟨⟨(R Z747 u16 16),(R Z4548 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),Z5258,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2457 u16 16),(R Z5839 u106 106),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3458,Z6799,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R (R Z7412 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1030,Z4967,Z1030,Z1030⟩,⟨(R u103 Z1797 103),Z5421,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2649 u60 60),Z6144,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4126,Z7524,(R u24 (R u8 Z372 8) 24)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5068,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u8 Z2049 8),(R Z5535 u106 106),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2841,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z574,Z4368,Z574,Z574⟩,⟨Z1408,Z5183,Z1408,Z1408⟩,⟨(R Z2290 u106 106),(R (R Z5691 u106 106) u126 126),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3211,(R Z6600 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4666 u106 106) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2500 49),Z5859,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3506,(R Z6857 u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z958,(R (R (R Z4724 u60 60) u124 124) u126 126),Z958,Z958⟩,⟨(R u93 Z1581 93),Z5335,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),Z5976,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3852,(R (R Z7447 u16 16) u80 80),(R Z188 u72 72)⟩,⟨(R u24 Z1096 24),Z4998,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1831,(R Z5457 u106 106),Z1831,Z1831⟩,⟨(R u49 Z2693 49),(R Z6230 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z491,Z4214,(R Z7743 u104 104),Z491⟩,⟨(R u93 Z1299 93),Z5104,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2197,(R (R (R Z5584 u60 60) u124 124) u126 126),Z2197,Z2197⟩,⟨(R u113 Z2921 113),Z6412,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z611,(R (R Z4457 u60 60) u124 124),Z611,Z611⟩,⟨Z1444,(R Z5215 u106 106),Z1444,Z1444⟩,⟨(R u45 Z2332 45),(R Z5733 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3316 u124 124) u126 126),Z6664,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R (R Z7191 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z989,Z4920,Z989,Z989⟩,⟨(R Z1655 u80 80),Z5368,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),(R Z6026 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3882,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u102 Z282 102)⟩,⟨(R Z1145 u88 88),(R Z5036 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1859,Z5494,Z1859,Z1859⟩,⟨(R u102 Z2776 102),(R (R Z6296 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z530,(R Z4248 u126 126),(R (R Z7807 u64 64) u104 104),Z530⟩,⟨Z1350,Z5127,Z1350,Z1350⟩,⟨Z2229,Z5607,Z2229,Z2229⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z6504 u104 104),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4508 u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1475 29),Z5237,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5752 u126 126),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3417,(R (R Z6780 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R Z7382 u64 64),(R u1 Z92 1)⟩,⟨Z1005,Z4952,Z1005,Z1005⟩,⟨Z1736,Z5407,Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z6092,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4105,(R (R Z7481 u16 16) u80 80),(R u103 Z344 103)⟩,⟨(R Z1195 u88 88),Z5053,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z5515,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨(R u103 Z2821 103),(R (R Z6324 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z557,Z4328,Z557,Z557⟩,⟨Z1388,(R Z5155 u126 126),Z1388,Z1388⟩,⟨Z2249,Z5649,Z2249,Z2249⟩,⟨(R Z3048 u124 124),Z6560,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4578 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5843 u106 106),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3465,Z6809,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R (R Z7417 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z1037 u88 88),Z4973,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z1808 103),Z5427,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2653 u60 60),Z6156,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4162 u106 106),Z7582,(R u65 Z434 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5072,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u45 Z2084 45),(R (R Z5539 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u24 Z2850 24),Z6352,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z581,Z4382,Z581,Z581⟩,⟨Z1412,Z5189,Z1412,Z1412⟩,⟨(R u45 Z2297 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3237,(R Z6612 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z906,Z4680,Z906,Z906⟩,⟨(R u93 Z1529 93),(R Z5308 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),(R Z5864 u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,Z6863,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3591,(R (R Z6933 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z923,Z4692,Z923,Z923⟩,⟨(R u29 Z1554 29),Z5316,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z5869 u60 60) u124 124) u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z158 8),Z3820,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u8 Z158 8)⟩,⟨Z1042,Z4980,Z1042,Z1042⟩,⟨Z1820,Z5437,Z1820,Z1820⟩,⟨Z2666,Z6180,Z2666,Z2666⟩⟩,⟨⟨Z455,(R (R Z4180 u60 60) u124 124),(R Z7605 u104 104),Z455⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z5085 u60 60) u124 124),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2139,(R (R (R Z5569 u60 60) u106 106) u124 124),Z2139,Z2139⟩,⟨Z2867,Z6376,Z2867,Z2867⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4411 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1418,Z5194,Z1418,Z1418⟩,⟨(R u109 Z2314 109),(R (R Z5702 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3261,(R Z6624 u104 104),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R (R Z7073 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z968,(R Z4731 u126 126),Z968,Z968⟩,⟨(R u93 Z1592 93),Z5347,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),Z5992,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3861,(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z193 u72 72)⟩,⟨(R u24 Z1111 24),(R Z5005 u106 106),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1836,(R Z5462 u126 126),Z1836,Z1836⟩,⟨Z2734,Z6252,Z2734,Z2734⟩⟩,⟨⟨Z506,Z4230,Z7750,Z506⟩,⟨Z1323,(R (R Z5112 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2210,Z5593,Z2210,Z2210⟩,⟨Z2942,Z6424,Z2942,Z2942⟩⟩,⟨⟨(R Z617 u80 80),Z4470,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1453,(R Z5220 u126 126),Z1453,Z1453⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5739,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3327,Z6696,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R (R Z7200 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u24 Z994 24),Z4932,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5376,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6046,Z2575,Z2575⟩⟩,⟨⟨(R u102 Z293 102),Z4050,(R (R Z7468 u16 16) u80 80),(R u102 Z293 102)⟩,⟨(R u24 Z1154 24),(R Z5041 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1867 u104 104),Z5499,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2796,(R (R Z6308 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z542,(R Z4287 u106 106),Z542,Z542⟩,⟨Z1357,Z5137,Z1357,Z1357⟩,⟨Z2236,(R Z5633 u106 106),Z2236,Z2236⟩,⟨Z3017,Z6528,Z3017,Z3017⟩⟩,⟨⟨(R Z719 u80 80),Z4536,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5245 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3433,(R (R Z6786 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u1 Z103 1)⟩,⟨Z1017,Z4960,Z1017,Z1017⟩,⟨Z1765,(R (R Z5412 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z6120,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4112 u60 60) u124 124),Z7490,(R u24 (R u8 Z356 8) 24)⟩,⟨Z1200,Z5058,Z1200,Z1200⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z5521,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R u103 Z2829 103),(R (R Z6334 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z563,Z4354,Z563,Z563⟩,⟨Z1396,(R (R Z5176 u106 106) u126 126),Z1396,Z1396⟩,⟨Z2260,Z5658,Z2260,Z2260⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6576,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4651 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),(R Z5275 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R (R Z5850 u60 60) u106 106) u124 124) u126 126),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3493,(R Z6838 u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R (R (R Z6938 u16 16) u80 80) u104 104),(R u1 Z18 1)⟩,⟨Z930,(R (R Z4711 u60 60) u124 124),Z930,Z930⟩,⟨(R u29 Z1564 29),Z5323,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z5956,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z175,Z3824,(R (R Z7440 u16 16) u80 80),Z175⟩,⟨(R u93 Z1076 93),Z4986,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z5442,Z1824,Z1824⟩,⟨(R Z2675 u124 124),Z6200,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z472,Z4196,(R Z7705 u104 104),Z472⟩,⟨(R u29 Z1255 29),Z5089,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2152,Z5573,Z2152,Z2152⟩,⟨(R Z2887 u104 104),Z6386,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z595,Z4422,Z595,Z595⟩,⟨Z1425,Z5203,Z1425,Z1425⟩,⟨(R u109 Z2320 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3300,Z6632,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z35,Z3668,(R (R Z7079 u16 16) u80 80),Z35⟩,⟨Z980,Z4908,Z980,Z980⟩,⟨Z1604,Z5357,Z1604,Z1604⟩,⟨(R u49 Z2532 49),Z6004,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R (R Z7456 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1131,(R (R Z5009 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1846,(R (R Z5470 u60 60) u124 124),Z1846,Z1846⟩,⟨(R Z2755 u38 38),Z6268,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R Z510 u106 106),Z4238,(R Z7781 u64 64),(R Z510 u106 106)⟩,⟨Z1332,Z5116,Z1332,Z1332⟩,⟨Z2217,Z5598,Z2217,Z2217⟩,⟨Z2963,Z6436,Z2963,Z2963⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4486 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1463 u124 124),(R Z5228 u106 106),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2383 45),(R (R Z5744 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3337,(R (R Z6716 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,(R (R Z7298 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z998,Z4936,Z998,Z998⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5399 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z6060,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z305 8),Z4071,(R (R Z7472 u16 16) u80 80),(R u8 Z305 8)⟩,⟨Z1186,(R Z5045 u126 126),Z1186,Z1186⟩,⟨(R u102 Z1967 102),(R Z5504 u126 126),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2811 u39 39),(R (R Z6313 u16 16) u80 80),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z546,Z4310,Z546,Z546⟩,⟨Z1368,Z5143,Z1368,Z1368⟩,⟨Z2240,Z5638,Z2240,Z2240⟩,⟨Z3038,(R Z6540 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z724,(R (R Z4543 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1490 93),Z5253,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R (R Z5787 u60 60) u124 124),Z2435,Z2435⟩,⟨Z3452,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R (R Z7408 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1024,(R Z4964 u126 126),Z1024,Z1024⟩,⟨Z1789,(R Z5417 u126 126),Z1789,Z1789⟩,⟨(R u113 Z2617 113),Z6134,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4119,Z7516,(R u24 (R u8 Z365 8) 24)⟩,⟨(R u24 Z1205 24),Z5063,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5527,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u103 Z2833 103),(R (R Z6340 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z568,(R (R Z4360 u60 60) u124 124),Z568,Z568⟩,⟨Z1405,(R (R Z5180 u60 60) u124 124),Z1405,Z1405⟩,⟨Z2277,(R Z5688 u106 106),Z2277,Z2277⟩,⟨(R Z3181 u64 64),Z6588,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4662 u60 60) u106 106) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),(R Z5297 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2491 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3500,(R Z6848 u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R (R Z6942 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z936,(R (R (R Z4721 u60 60) u124 124) u126 126),Z936,Z936⟩,⟨(R u29 Z1568 29),Z5329,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2520 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z182,Z3845,(R (R Z7444 u16 16) u80 80),Z182⟩,⟨(R u93 Z1088 93),Z4990,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1828,Z5449,Z1828,Z1828⟩,⟨(R Z2680 u124 124),Z6220,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z483,Z4206,Z7734,Z483⟩,⟨(R u93 Z1287 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,(R Z5579 u126 126),Z2159,Z2159⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6398 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z605,(R Z4442 u106 106),Z605,Z605⟩,⟨Z1440,Z5209,Z1440,Z1440⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R Z5714 u60 60) u124 124),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z6648,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R Z7145 u104 104),(R u1 Z40 1)⟩,⟨Z985,Z4916,Z985,Z985⟩,⟨Z1645,Z5362,Z1645,Z1645⟩,⟨(R u113 Z2552 113),Z6016,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3879,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u8 Z249 8)⟩,⟨(R Z1142 u88 88),Z5016,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1853,(R (R (R Z5491 u60 60) u106 106) u124 124),Z1853,Z1853⟩,⟨(R u102 Z2770 102),Z6284,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z518,(R (R Z4244 u60 60) u124 124),(R Z7800 u104 104),Z518⟩,⟨Z1346,(R (R Z5124 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2223,Z5604,Z2223,Z2223⟩,⟨(R Z2970 u60 60),Z6496,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z671,(R (R Z4503 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1471 29),(R Z5233 u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2395 45),Z5749,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3357,Z6766,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,(R (R Z7305 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u24 Z1002 24),Z4948,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1733 u38 38),Z5403,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2589 49),Z6078,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4079,(R (R Z7477 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1192,Z5050,Z1192,Z1192⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R Z5508 u126 126),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨Z2817,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2817,Z2817⟩⟩,⟨⟨Z551,Z4319,Z551,Z551⟩,⟨Z1380,Z5147,Z1380,Z1380⟩,⟨Z2244,(R (R Z5644 u60 60) u124 124),Z2244,Z2244⟩,⟨Z3044,Z6548,Z3044,Z3044⟩⟩,⟨⟨(R Z748 u16 16),Z4552,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5261 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z5840 u60 60) u106 106) u124 124),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3460,Z6800,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R (R Z7413 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1031,Z4968,Z1031,Z1031⟩,⟨(R u103 Z1798 103),(R Z5424 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2650 u60 60),Z6146,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4132,Z7532,(R u1 Z408 1)⟩,⟨(R u24 Z1210 24),Z5069,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u8 Z2050 8),Z5536,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u24 Z2844 24),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z575,Z4378,Z575,Z575⟩,⟨Z1409,(R (R Z5184 u60 60) u124 124),Z1409,Z1409⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5692 u106 106),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3233 u64 64),(R Z6602 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z883,(R (R Z4668 u106 106) u126 126),Z883,Z883⟩,⟨(R u29 Z1510 29),Z5302,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2502 49),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3519,(R Z6858 u104 104),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,Z6956,(R u65 Z26 65)⟩,⟨Z959,(R (R Z4726 u60 60) u124 124),Z959,Z959⟩,⟨(R u93 Z1582 93),Z5336,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),Z5978,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3853,(R (R Z7448 u16 16) u80 80),(R Z189 u72 72)⟩,⟨(R u24 Z1099 24),(R (R Z4999 u60 60) u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1832,Z5458,Z1832,Z1832⟩,⟨(R u49 Z2700 49),(R (R Z6233 u16 16) u80 80),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z496,(R Z4226 u106 106),(R Z7744 u104 104),Z496⟩,⟨Z1304,(R Z5108 u106 106),Z1304,Z1304⟩,⟨Z2198,(R (R Z5585 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u113 Z2927 113),Z6414,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4458 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1445,Z5216,Z1445,Z1445⟩,⟨(R u45 Z2333 45),(R Z5734 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3318,Z6668,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R (R Z7192 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u24 Z990 24),Z4921,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5369,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),Z6030,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3883,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u102 Z283 102)⟩,⟨Z1146,(R Z5037 u106 106),Z1146,Z1146⟩,⟨Z1860,Z5495,Z1860,Z1860⟩,⟨(R u102 Z2779 102),(R (R Z6298 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z531,Z4250,(R Z7813 u104 104),Z531⟩,⟨Z1353,Z5132,Z1353,Z1353⟩,⟨Z2230,(R Z5610 u106 106),Z2230,Z2230⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6508,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z695 u16 16),Z4515,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1476 29),(R Z5240 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2411 109),(R Z5768 u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3422,(R (R Z6782 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R (R Z7398 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u24 Z1006 24),Z4953,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1737 u38 38),Z5408,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2603 113),Z6108,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4106,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u103 Z345 103)⟩,⟨(R Z1196 u88 88),(R (R (R Z5054 u60 60) u124 124) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5516,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2822,(R (R Z6326 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z559,Z4330,Z559,Z559⟩,⟨Z1389,Z5156,Z1389,Z1389⟩,⟨Z2251,(R (R (R Z5650 u60 60) u124 124) u126 126),Z2251,Z2251⟩,⟨(R Z3049 u124 124),Z6564,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4579 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5266 u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2467,(R (R (R Z5844 u60 60) u106 106) u124 124),Z2467,Z2467⟩,⟨Z3467,Z6811,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3811,(R (R Z7420 u16 16) u80 80),Z141⟩,⟨(R Z1038 u88 88),Z4974,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z1809 103),(R (R Z5428 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2654 u60 60),Z6160,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4167,(R Z7587 u64 64),(R u65 Z441 65)⟩,⟨(R u24 Z1214 24),Z5073,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2121 109),(R Z5540 u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,Z6360,Z2852,Z2852⟩⟩,⟨⟨Z585,(R Z4395 u106 106),Z585,Z585⟩,⟨Z1413,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1413,Z1413⟩,⟨(R u45 Z2298 45),Z5697,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3242,(R Z6614 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z907,(R (R Z4682 u60 60) u124 124),Z907,Z907⟩,⟨(R u93 Z1531 93),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z5865,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3572,(R Z6873 u64 64),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3595,(R (R Z6935 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z924,(R (R Z4699 u60 60) u124 124),Z924,Z924⟩,⟨(R u29 Z1555 29),Z5317,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),(R (R Z5870 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z159 8),Z3821,(R (R Z7437 u16 16) u80 80),(R u8 Z159 8)⟩,⟨(R u29 Z1044 29),Z4981,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,Z5439,Z1821,Z1821⟩,⟨Z2667,Z6184,Z2667,Z2667⟩⟩,⟨⟨Z459,(R Z4184 u126 126),Z7612,Z459⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z5086 u126 126),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2148,(R (R Z5570 u106 106) u126 126),Z2148,Z2148⟩,⟨Z2868,Z6378,Z2868,Z2868⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4412 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1419,Z5197,Z1419,Z1419⟩,⟨(R u109 Z2316 109),(R Z5703 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,(R (R Z6626 u64 64) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R (R (R Z7074 u16 16) u80 80) u104 104),(R u65 Z31 65)⟩,⟨Z969,(R Z4732 u126 126),Z969,Z969⟩,⟨(R u93 Z1593 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),Z5996,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u1 Z195 1)⟩,⟨Z1114,Z5006,Z1114,Z1114⟩,⟨Z1837,(R Z5466 u106 106),Z1837,Z1837⟩,⟨Z2743,Z6256,Z2743,Z2743⟩⟩,⟨⟨(R Z507 u106 106),Z4231,(R Z7753 u64 64),(R Z507 u106 106)⟩,⟨Z1327,(R Z5113 u126 126),Z1327,Z1327⟩,⟨Z2211,Z5594,Z2211,Z2211⟩,⟨Z2946,Z6426,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4471,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1456,Z5221,Z1456,Z1456⟩,⟨(R u109 Z2359 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3328,Z6704,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨(R u24 Z995 24),Z4933,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5377,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z6048,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4055,(R (R Z7469 u16 16) u80 80),(R Z294 u72 72)⟩,⟨(R u24 Z1155 24),Z5042,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1869 u104 104),(R (R Z5500 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2802,(R (R Z6309 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z543,Z4298,Z543,Z543⟩,⟨Z1358,Z5138,Z1358,Z1358⟩,⟨Z2237,(R Z5634 u106 106),Z2237,Z2237⟩,⟨Z3018,Z6534,Z3018,Z3018⟩⟩,⟨⟨(R Z720 u80 80),Z4538,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1487 93),Z5246,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5780 u60 60) u124 124),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3434,(R (R Z6787 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R (R Z7404 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1018,Z4961,Z1018,Z1018⟩,⟨(R Z1786 u39 39),Z5414,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2614 113),Z6128,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4114 u126 126),Z7494,(R u24 (R u8 Z359 8) 24)⟩,⟨(R u24 Z1202 24),Z5060,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5522,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R u103 Z2830 103),(R (R Z6336 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z564,Z4355,Z564,Z564⟩,⟨Z1401,(R Z5177 u106 106),Z1401,Z1401⟩,⟨(R Z2266 u60 60),(R (R Z5660 u60 60) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6578,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4658 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1503 29),(R Z5294 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z5851 u60 60) u106 106) u124 124),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3495,Z6839,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R (R Z6939 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z932,(R (R Z4712 u60 60) u124 124),Z932,Z932⟩,⟨(R u29 Z1565 29),(R (R Z5324 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),Z5960,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z176,Z3825,(R (R Z7441 u16 16) u80 80),Z176⟩,⟨(R u93 Z1077 93),Z4987,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z5443,Z1825,Z1825⟩,⟨(R Z2676 u124 124),(R Z6202 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z475,Z4200,Z7715,Z475⟩,⟨Z1278,Z5090,Z1278,Z1278⟩,⟨Z2156,(R (R Z5574 u60 60) u124 124),Z2156,Z2156⟩,⟨(R Z2888 u88 88),Z6388,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z599,Z4426,Z599,Z599⟩,⟨Z1427,(R (R Z5205 u60 60) u124 124),Z1427,Z1427⟩,⟨(R u109 Z2321 109),(R Z5710 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3310,Z6636,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R (R Z7080 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z981,Z4910,Z981,Z981⟩,⟨Z1606,Z5358,Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z6006,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R (R Z7457 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1138,(R Z5010 u126 126),Z1138,Z1138⟩,⟨Z1847,Z5472,Z1847,Z1847⟩,⟨(R Z2757 u38 38),Z6272,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4241 u60 60) u124 124),(R Z7797 u104 104),(R Z511 u106 106)⟩,⟨Z1335,Z5117,Z1335,Z1335⟩,⟨Z2219,(R Z5601 u106 106),Z2219,Z2219⟩,⟨Z2965,Z6440,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4487 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1464 u124 124),Z5229,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2385 45),Z5746,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3339,(R Z6730 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3732,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u65 Z69 65)⟩,⟨Z999,Z4942,Z999,Z999⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6064,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z308 8),Z4074,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u8 Z308 8)⟩,⟨Z1187,Z5046,Z1187,Z1187⟩,⟨(R u102 Z1968 102),Z5505,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2812 u39 39),(R (R Z6314 u16 16) u80 80),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z547,Z4314,Z547,Z547⟩,⟨Z1369,Z5144,Z1369,Z1369⟩,⟨Z2241,Z5639,Z2241,Z2241⟩,⟨Z3041,Z6542,Z3041,Z3041⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4544 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2440,(R Z5788 u126 126),Z2440,Z2440⟩,⟨Z3454,Z6793,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3771,(R (R Z7409 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1025,Z4965,Z1025,Z1025⟩,⟨(R Z1791 u39 39),Z5419,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2628,(R Z6138 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z366 8),Z4120,(R Z7521 u64 64),(R u8 Z366 8)⟩,⟨(R u24 Z1206 24),(R Z5066 u106 106),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2047,(R (R Z5529 u60 60) u124 124),Z2047,Z2047⟩,⟨Z2835,(R (R Z6342 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z569,(R Z4363 u126 126),Z569,Z569⟩,⟨Z1406,(R Z5181 u126 126),Z1406,Z1406⟩,⟨Z2286,(R Z5689 u106 106),Z2286,Z2286⟩,⟨(R Z3182 u64 64),Z6592,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4663 u60 60) u106 106) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),Z5298,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2495 49),(R (R Z5857 u60 60) u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3501,Z6849,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R (R Z6943 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z941,(R (R (R Z4722 u60 60) u124 124) u126 126),Z941,Z941⟩,⟨(R u29 Z1569 29),Z5330,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),(R (R Z5972 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z183,Z3847,(R (R (R Z7445 u16 16) u80 80) u104 104),Z183⟩,⟨Z1091,(R Z4995 u106 106),Z1091,Z1091⟩,⟨Z1829,(R (R Z5451 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u49 Z2682 49),Z6224,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z486,Z4210,(R Z7740 u64 64),Z486⟩,⟨(R u93 Z1292 93),(R Z5100 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z5580,Z2189,Z2189⟩,⟨(R (R Z2892 u88 88) u104 104),Z6408,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z606,(R Z4443 u106 106),Z606,Z606⟩,⟨Z1441,Z5211,Z1441,Z1441⟩,⟨Z2329,(R Z5715 u126 126),Z2329,Z2329⟩,⟨(R Z3314 u126 126),Z6656,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R (R Z7151 u64 64) u104 104),(R u1 Z41 1)⟩,⟨Z986,(R (R Z4918 u60 60) u124 124),Z986,Z986⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5366 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z6020,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3880,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u8 Z261 8)⟩,⟨(R Z1143 u88 88),Z5017,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1854,(R (R Z5492 u106 106) u126 126),Z1854,Z1854⟩,⟨(R u102 Z2772 102),Z6288,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z519,(R Z4246 u126 126),(R Z7801 u104 104),Z519⟩,⟨Z1347,(R Z5125 u126 126),Z1347,Z1347⟩,⟨Z2224,(R (R Z5605 u60 60) u124 124),Z2224,Z2224⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6500,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4504 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1472 29),Z5234,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2398 45),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3359,Z6770,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨Z1003,(R (R Z4949 u60 60) u124 124),Z1003,Z1003⟩,⟨(R Z1734 u38 38),Z5404,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2590 49),Z6084,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4094 u106 106),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u103 Z342 103)⟩,⟨Z1193,(R (R Z5051 u60 60) u124 124),Z1193,Z1193⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z5510,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R u103 Z2819 103),(R (R Z6321 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z555,Z4322,Z555,Z555⟩,⟨Z1382,(R Z5150 u106 106),Z1382,Z1382⟩,⟨Z2246,(R (R Z5647 u60 60) u124 124),Z2246,Z2246⟩,⟨(R Z3046 u124 124),Z6552,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z750,(R Z4563 u106 106),Z750,Z750⟩,⟨(R u93 Z1495 93),Z5263,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5841 u106 106) u126 126),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3462,(R Z6805 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z128 65)⟩,⟨Z1035,Z4969,Z1035,Z1035⟩,⟨Z1799,Z5425,Z1799,Z1799⟩,⟨Z2651,Z6148,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z414 1),Z4136,Z7546,(R u1 Z414 1)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R Z5070 u60 60) u124 124),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R (R Z2051 u38 38) u39 39),Z5537,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2846,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z579,Z4379,Z579,Z579⟩,⟨Z1410,(R (R Z5187 u60 60) u124 124),Z1410,Z1410⟩,⟨(R (R Z2292 u106 106) u124 124),Z5693,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3234 u64 64),(R Z6604 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z894,(R Z4670 u106 106),Z894,Z894⟩,⟨(R u93 Z1527 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R (R Z5861 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3525,(R Z6860 u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R (R Z7015 u64 64) u104 104),(R u65 Z27 65)⟩,⟨Z960,(R (R Z4727 u60 60) u124 124),Z960,Z960⟩,⟨(R u93 Z1583 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),Z5980,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3854,(R (R Z7449 u16 16) u80 80),(R Z190 u72 72)⟩,⟨Z1105,(R Z5000 u126 126),Z1105,Z1105⟩,⟨Z1833,Z5459,Z1833,Z1833⟩,⟨(R u113 Z2708 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z497,(R Z4227 u106 106),(R (R Z7747 u64 64) u104 104),Z497⟩,⟨Z1307,Z5109,Z1307,Z1307⟩,⟨Z2199,(R Z5586 u126 126),Z2199,Z2199⟩,⟨(R u113 Z2933 113),Z6416,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4459 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1447,Z5217,Z1447,Z1447⟩,⟨(R u45 Z2335 45),(R (R (R Z5735 u60 60) u106 106) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3323,Z6676,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R (R (R Z7194 u16 16) u80 80) u104 104),(R u1 Z45 1)⟩,⟨Z991,Z4922,Z991,Z991⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5370 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z6036,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z290,Z3885,(R (R (R Z7465 u16 16) u80 80) u104 104),Z290⟩,⟨(R Z1147 u88 88),(R Z5038 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1864,(R (R Z5496 u60 60) u124 124),Z1864,Z1864⟩,⟨(R Z2782 u126 126),(R (R Z6300 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z536,Z4252,(R (R Z7816 u64 64) u104 104),Z536⟩,⟨Z1354,Z5133,Z1354,Z1354⟩,⟨Z2231,(R (R Z5614 u60 60) u124 124),Z2231,Z2231⟩,⟨Z2999,Z6512,Z2999,Z2999⟩⟩,⟨⟨Z714,(R Z4527 u106 106),Z714,Z714⟩,⟨(R u29 Z1483 29),Z5241,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2412 109),(R Z5770 u106 106),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3427,(R (R Z6783 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R (R Z7400 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u24 Z1007 24),Z4954,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u102 Z1750 102),(R (R Z5409 u60 60) u124 124),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2604 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4107,(R (R Z7484 u16 16) u80 80),(R u103 Z346 103)⟩,⟨(R Z1197 u88 88),(R (R Z5055 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2021 103),(R (R Z5518 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2823 103),(R (R Z6328 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z560,Z4331,Z560,Z560⟩,⟨Z1391,(R Z5173 u106 106),Z1391,Z1391⟩,⟨Z2253,(R (R Z5651 u60 60) u124 124),Z2253,Z2253⟩,⟨(R Z3050 u124 124),(R Z6570 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4580 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1499 93),Z5267,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2473,(R (R (R Z5847 u60 60) u106 106) u124 124),Z2473,Z2473⟩,⟨Z3488,Z6812,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3813,(R (R Z7421 u16 16) u80 80),(R u8 Z146 8)⟩,⟨Z1039,(R (R Z4976 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1815,(R Z5429 u126 126),Z1815,Z1815⟩,⟨Z2660,Z6164,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z446 65),Z4176,(R Z7589 u104 104),(R u65 Z446 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5082,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u109 Z2122 109),(R (R Z5548 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2853 24),Z6362,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z586 u16 16),Z4398,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1414,(R (R Z5191 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u45 Z2302 45),Z5698,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3244,(R Z6616 u104 104),Z3244,Z3244⟩⟩,⟨⟨Z920,(R (R Z4683 u60 60) u124 124),Z920,Z920⟩,⟨(R u93 Z1532 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3575,(R (R Z6886 u16 16) u80 80),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36229 ok36229)
