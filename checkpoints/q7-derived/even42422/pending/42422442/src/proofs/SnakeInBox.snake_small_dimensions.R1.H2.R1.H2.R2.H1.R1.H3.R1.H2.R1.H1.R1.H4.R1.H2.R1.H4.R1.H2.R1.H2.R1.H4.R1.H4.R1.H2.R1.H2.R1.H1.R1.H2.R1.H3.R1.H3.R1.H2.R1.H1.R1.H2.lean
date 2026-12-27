import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s22721 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158389555296) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 1130481580922486792) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044953874094915720) (lf 1130538761970434152) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 62129856716849)) (node (node (lf 1006739467) (lf 1080950780444147742) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 738668412469018638) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511432038939215151126) (lf 738668406630514702) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7852597305)) (node (node (lf 1220629) (lf 8264961095818015064110) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 138004682096672) (lf 31339772698647) (lf 31339772698647)) (node (lf 6375989279) (lf 101160438923296) (lf 6375989279) (lf 6375989279)) (lf 3309861)) (node (node (lf 85837127663781805736280084) (lf 918839885421969472) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559197) (lf 1107982275759226928) (lf 12953559197) (lf 12953559197)) (lf 15638257831) (lf 3195235))) (node (node (node (lf 1089541) (lf 774704906270769180) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582308) (lf 891797947497889800) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1062962225558880396) (lf 8559919828922833928200) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132507124957360)) (node (node (lf 918820095354028164) (lf 105561572507688) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3288719401) (lf 1062934733740933134) (lf 3288719401) (lf 3288719401)) (node (lf 14564384981) (lf 8560027918612425900046) (lf 14564384981) (lf 14564384981)) (lf 8523849793)) (node (node (lf 14295408773) (lf 954858786970566702) (lf 14295408773) (lf 14295408773)) (node (lf 135801968320663) (lf 137999715794980) (lf 135801968320663) (lf 135801968320663)) (node (lf 843877) (lf 792723699739787300) (lf 843877) (lf 843877)) (lf 3506479)) (node (node (lf 105014031999119) (lf 1008918473160114252) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 1130512371275055172) (lf 12819292335) (lf 12819292335)) (lf 7315742763) (lf 3252619))) (node (node (node (lf 13221601413) (lf 963857187447570462) (lf 13221601413) (lf 13221601413)) (node (lf 90671650296583557193433100) (lf 698136016963354636) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7583965263) (lf 9076590792574226530312) (lf 7583965263) (lf 7583965263)) (lf 7852433461)) (node (node (lf 95667109314694) (lf 1080981565829988392) (lf 95667109314694) (lf 95667109314694)) (node (lf 7717969971) (lf 1130522263658627092) (lf 7717969971) (lf 7717969971)) (node (lf 1827027) (lf 8560027921910960783380) (lf 1827027) (lf 1827027)) (lf 3326211)) (node (node (lf 14429708439) (lf 8265060178308352278580) (lf 14429708439) (lf 14429708439)) (node (lf 12416639157) (lf 91269867634726) (lf 12416639157) (lf 12416639157)) (node (lf 7852597349) (lf 8560262117887677497380) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 1351843) (lf 1080980466318344270) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 1044943975603830854) (lf 565315) (lf 565315)) (lf 1080994218402152652) (lf 1008895937198424092))) (node (node (node (lf 10134560903) (lf 8265006123018195828766) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488486540) (lf 85221547048972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400632852) (lf 738667310071709708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 135805928128694)) (node (node (lf 5435924489) (lf 864785694777147436) (lf 5435924489) (lf 5435924489)) (node (lf 99517816152213) (lf 1130537656955863062) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389369933) (lf 891802890870751264) (lf 8389369933) (lf 8389369933)) (lf 3277077)) (node (node (lf 14564139145) (lf 8265060179407863906358) (lf 14564139145) (lf 14564139145)) (node (lf 2056371) (lf 882802294390292528) (lf 2056371) (lf 2056371)) (node (lf 16443547813) (lf 9076861034940148318264) (lf 16443547813) (lf 16443547813)) (lf 3457359)) (node (node (lf 56628540153895) (lf 1080980467258097748) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736550504384708614) (lf 138005084799056) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 110620845065368920025317422) (lf 107215269642304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939777148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1130485978969063432) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 1108015261108060268) (lf 13758980235) (lf 13758980235)) (lf 7584194641)) (node (node (lf 1155085) (lf 918829986595848232) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 1130500273023090702) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804116066455) (lf 891790796242812942) (lf 135804116066455) (lf 135804116066455)) (lf 729145)) (node (node (lf 10182836931262867980292) (lf 864786794288775214) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424633159703) (lf 135248185573408) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038111) (lf 1107994367903711264) (lf 14967038111) (lf 14967038111)) (lf 3309863)) (node (node (lf 846763051944411276) (lf 105561438404672) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 101165472284728) (lf 1564735) (lf 1564735)) (lf 16577781959) (lf 3178857))) (node (node (node (lf 4630585349) (lf 8264961085922410414108) (lf 4630585349) (lf 4630585349)) (node (lf 7181033515) (lf 972862740790706184) (lf 7181033515) (lf 7181033515)) (node (lf 61028331806791) (lf 9002650693891923230728) (lf 61028331806791) (lf 61028331806791)) (lf 16577896691)) (node (node (lf 918828892453707908) (lf 1008918473160097832) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362477613) (lf 1130534357884059662) (lf 4362477613) (lf 4362477613)) (node (lf 15101272277) (lf 6789194530728616263694) (lf 15101272277) (lf 15101272277)) (lf 8523751521)) (node (node (lf 7822230220957683957892) (lf 1008901982364893230) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 1071946881670430756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1892581) (lf 9076590807967389319204) (lf 1892581) (lf 1892581)) (lf 3408183)) (node (node (lf 999903581552459918) (lf 8265096220299510841420) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35737953509409) (lf 1044942876092203076) (lf 35737953509409) (lf 35737953509409)) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 1105927) (lf 774706005648179230) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 85221546655756) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716473473078771788) (lf 639588115048153100) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 134706416484532)) (node (node (lf 1006739465) (lf 123153624596520) (lf 1006739465) (lf 1006739465)) (node (lf 16308953267) (lf 1130534358286712852) (lf 16308953267) (lf 16308953267)) (node (lf 1728715) (lf 747680004065984534) (lf 1728715) (lf 1728715)) (lf 3514795)) (node (node (lf 118209782145171) (lf 954862085371232308) (lf 118209782145171) (lf 118209782145171)) (node (lf 499763) (lf 1044926383417786406) (lf 499763) (lf 499763)) (node (lf 7315693637) (lf 9076897052742051069988) (lf 7315693637) (lf 7315693637)) (lf 3260741)) (node (node (lf 1351717) (lf 117656200593486) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 1071965573368102982) (lf 55531042086981) (lf 55531042086981)) (lf 1067481769849749676) (lf 1008913529518686238))) (node (node (node (lf 11208351879) (lf 963857187447881758) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 1044920335097200652) (lf 61026184060943) (lf 61026184060943)) (node (lf 9003002018649834406084) (lf 7969786150348663422988) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986913385)) (node (node (lf 3288604681) (lf 8855355984270085161004) (lf 3288604681) (lf 3288604681)) (node (lf 101716973625493) (lf 91269867290656) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305037) (lf 1098968476816801824) (lf 15101305037) (lf 15101305037)) (lf 3391773)) (node (node (lf 118759605043336) (lf 100063880265782) (lf 118759605043336) (lf 118759605043336)) (node (lf 9224227824150015983770) (lf 96767425773616) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7986815079) (lf 9076897071433748742214) (lf 7986815079) (lf 7986815079)) (lf 3424599)) (node (node (lf 100617059360903) (lf 1080981566635507798) (lf 100617059360903) (lf 100617059360903)) (node (lf 15637995717) (lf 1130531064315183192) (lf 15637995717) (lf 15637995717)) (lf 1080995317913796782) (lf 112163273277516)))) (node (node (node (node (lf 1597573) (lf 8264852999531353325596) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 747682759421771784) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162573) (lf 1108016360619688046) (lf 59928820162573) (lf 59928820162573)) (lf 62129454063665)) (node (node (lf 95118293049483) (lf 1008905279020367912) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715651750) (lf 1130511268139532302) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076770979996205891734) (lf 1107963581577822222) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056435)) (node (node (lf 10537312403) (lf 963865983540903982) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730988573316399126) (lf 747687706351681572) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510288929) (lf 1108004263508508704) (lf 6510288929) (lf 6510288929)) (lf 3375405)) (node (node (lf 8117414155484147122316) (lf 954868682575216704) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 1044936279022436408) (lf 4228309023) (lf 4228309023)) (lf 1908841) (lf 3195245))) (node (node (node (lf 4630683653) (lf 918820094212669468) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1062934733338279944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61029271330887) (lf 1107960283042938888) (lf 61029271330887) (lf 61029271330887)) (lf 16309182643)) (node (node (lf 5301854223) (lf 117653516173352) (lf 5301854223) (lf 5301854223)) (node (lf 132504104607919) (lf 747682760227078164) (lf 132504104607919) (lf 132504104607919)) (node (lf 778333) (lf 1071934784022380558) (lf 778333) (lf 778333)) (lf 925793)) (node (node (lf 10256777031044682629126) (lf 95665968349230) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 31339772813353) (lf 792724804284579878) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925351) (lf 882795692287361060) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 6509830175) (lf 963882478899740748) (lf 6509830175) (lf 6509830175)) (node (lf 106115691389105) (lf 1130534361507938372) (lf 106115691389105) (lf 106115691389105)) (lf 110016824881924623630630956) (lf 3441023))) (node (node (node (lf 4764803079) (lf 783713204902936606) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577765) (lf 1130494775330652172) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 6493920523659648335884) (lf 14295916691) (lf 14295916691)) (lf 7986896983)) (node (node (lf 2214715401) (lf 8456732712) (lf 2214715401) (lf 2214715401)) (node (lf 31339638464533) (lf 85222217744406) (lf 31339638464533) (lf 31339638464533)) (node (lf 1663131) (lf 7231862349700968775702) (lf 1663131) (lf 1663131)) (lf 3293449)) (node (node (lf 10134659209) (lf 1008905281033994292) (lf 10134659209) (lf 10134659209)) (node (lf 1548467) (lf 1071947981182058534) (lf 1548467) (lf 1548467)) (node (lf 15906709733) (lf 9076626837863919976486) (lf 15906709733) (lf 15906709733)) (lf 3211591)) (node (node (lf 99517413499013) (lf 131949717749838) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910645915652) (lf 118757658394704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 69826572574799) (lf 131952334995496))) (node (node (node (lf 7305658333200028598407) (lf 86869874950174) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122169894) (lf 1130534357749841932) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003002017000365523092) (lf 1098955282677628940) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 974905)) (node (node (lf 10035244966473235529736) (lf 963864886579478572) (lf 10035244966473235529736) (lf 10035244966473235529736)) (node (lf 134702322458773) (lf 138001863180320) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832738461) (lf 891803990382395424) (lf 14832738461) (lf 14832738461)) (lf 3359007)) (node (node (lf 221203) (lf 8855401025763917086774) (lf 221203) (lf 221203)) (node (lf 4094074925) (lf 1044931880975925296) (lf 4094074925) (lf 4094074925)) (node (lf 7449927751) (lf 9076861052532334362712) (lf 7449927751) (lf 7449927751)) (lf 3440987)) (node (node (lf 1035923583015338118) (lf 1080987064327864416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15637995657) (lf 1130537661385048152) (lf 15637995657) (lf 15637995657)) (lf 131407344877742) (lf 13087244366)))) (node (node (node (node (lf 1204363) (lf 85770363011100) (lf 1204363) (lf 1204363)) (node (lf 57728186064937) (lf 828747552714588168) (lf 57728186064937) (lf 57728186064937)) (node (lf 130305886822541) (lf 630578716770140168) (lf 130305886822541) (lf 130305886822541)) (lf 132507057856689)) (node (node (lf 112710479093893) (lf 918839882200645672) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941189365801) (lf 137998239399950) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332287348821) (lf 7231862345302922264590) (lf 53332287348821) (lf 53332287348821)) (lf 8523800687)) (node (node (lf 10537312389) (lf 95665967972398) (lf 10537312389) (lf 10537312389)) (node (lf 135802505339063) (lf 882795697320525860) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709958095064) (lf 1108019656671526944) (lf 123709958095064) (lf 123709958095064)) (lf 3506477)) (node (node (lf 86440483642843358226989070) (lf 1008911878103760960) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8523341855) (lf 1130534360702631992) (lf 8523341855) (lf 8523341855)) (lf 16175145189) (lf 3244399))) (node (node (node (lf 11074084997) (lf 963856090620674076) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 1098963530357309448) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843434573) (lf 6494001586253917896712) (lf 62127843434573) (lf 62127843434573)) (lf 68727329415253)) (node (node (lf 96217938911371) (lf 1080980466318344232) (lf 96217938911371) (lf 96217938911371)) (node (lf 131954281685164) (lf 1130511268542185492) (lf 131954281685164) (lf 131954281685164)) (node (lf 1810643) (lf 738671705165398036) (lf 1810643) (lf 1810643)) (lf 3187075)) (node (node (lf 12282159251) (lf 7822284277342989189172) (lf 12282159251) (lf 12282159251)) (node (lf 4362543157) (lf 882796796832153638) (lf 4362543157) (lf 4362543157)) (node (lf 1990891) (lf 1062939679261327396) (lf 1990891) (lf 1990891)) (lf 3522875)) (node (node (lf 303139) (lf 1080976069077368908) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 1130538759554515012) (lf 106115624304824) (lf 106115624304824)) (lf 130307900154029) (lf 116561319460899))) (node (node (node (lf 2617434119) (lf 810734802801426462) (lf 2617434119) (lf 2617434119)) (node (lf 130304812884133) (lf 1130504670935449612) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327403610181) (lf 76971182915596) (lf 64327403610181) (lf 64327403610181)) (lf 69826975260727)) (node (node (lf 5436088335) (lf 7896026213243641315372) (lf 5436088335) (lf 5436088335)) (node (lf 93091568025198314593337364) (lf 1130512368188047382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321693) (lf 9076897045045469675542) (lf 6510321693) (lf 6510321693)) (lf 3490065)) (node (node (lf 14564139159) (lf 8265006136212335362102) (lf 14564139159) (lf 14564139159)) (node (lf 1564843) (lf 1107976778201088038) (lf 1564843) (lf 1564843)) (node (lf 16443613413) (lf 828759093828583472) (lf 16443613413) (lf 16443613413)) (lf 3342663)) (node (node (lf 1026919682161262724) (lf 963886876812034132) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172895966150788) (lf 129752774836304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 61030076637231) (lf 963864884028997667))) (node (node (node (lf 1188972292462395396) (lf 963857190132301854) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 97318524510351) (lf 1130538755796418572) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 6051198666989325418510) (lf 48934106488855) (lf 48934106488855)) (lf 958569)) (node (node (lf 10134659219) (lf 94566456721452) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 138003205521440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376054863) (lf 96762392346656) (lf 6376054863) (lf 6376054863)) (lf 3490079)) (node (node (lf 1269899) (lf 1008906380545622070) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 1071953478740197424) (lf 8389107757) (lf 8389107757)) (lf 6912794663) (lf 3318163)) (node (node (lf 31338833174565) (lf 96767426125872) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638143113) (lf 1130534363923857512) (lf 15638143113) (lf 15638143113)) (lf 62129856946225) (lf 117656200593443))))) (node (node (node (node (node (lf 155653) (lf 123156242088032) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 698139315229851656) (lf 57727649128487) (lf 57727649128487)) (node (lf 127557845958792) (lf 1071986464089030764) (lf 127557845958792) (lf 127557845958792)) (lf 7584194665)) (node (node (lf 9597722763) (lf 86869875327006) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 747682759824424974) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804250415303) (lf 747675606019473422) (lf 135804250415303) (lf 135804250415303)) (lf 7852466233)) (node (node (lf 29139004465171) (lf 819750798014988334) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508519) (lf 138005084799008) (lf 65424767508519) (lf 65424767508519)) (node (lf 8523603999) (lf 1107986671322202144) (lf 8523603999) (lf 8523603999)) (lf 3326245)) (node (node (lf 85837127663781805736280076) (lf 918839885556187200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 1130538758212337712) (lf 12685058221) (lf 12685058221)) (lf 16577847527) (lf 3228003))) (node (node (node (lf 872488965) (lf 7895990175650529263644) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 1130512367248523272) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 9002641686692668473352) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132506990739632)) (node (node (lf 918828891447050372) (lf 112155421147176) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362477615) (lf 1130533258372415502) (lf 4362477615) (lf 4362477615)) (node (lf 14564384981) (lf 8781388847497343172622) (lf 14564384981) (lf 14564384981)) (lf 1040497)) (node (node (lf 14295670933) (lf 8855401021365870575662) (lf 14295670933) (lf 14295670933)) (node (lf 7010591510958326464662) (lf 972867689868099620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 827427) (lf 7969786163542802956324) (lf 827427) (lf 827427)) (lf 3522863)) (node (node (lf 122606218043535) (lf 1080976068271784012) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 107762542051396) (lf 12819292319) (lf 12819292319)) (lf 16040960235) (lf 3449251))) (node (node (node (lf 11074183301) (lf 86869740421150) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 1130481581190922252) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223437) (lf 1107960283043332104) (lf 6510223437) (lf 6510223437)) (lf 68727329169461)) (node (node (lf 95668115988618) (lf 117656066375720) (lf 95668115988618) (lf 95668115988618)) (node (lf 12282405043) (lf 1044920335634071572) (lf 12282405043) (lf 12282405043)) (node (lf 1827019) (lf 792714903646765076) (lf 1827019) (lf 1827019)) (lf 3350935)) (node (node (lf 14429642887) (lf 1008905279020580916) (lf 14429642887) (lf 14429642887)) (node (lf 12953526455) (lf 137999850012710) (lf 12953526455) (lf 12953526455)) (node (lf 7047258181) (lf 9002983975657512042532) (lf 7047258181) (lf 7047258181)) (lf 3178821)) (node (node (lf 1368227) (lf 1008923970718318670) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 1130531063107223622) (lf 581699) (lf 581699)) (lf 1080994218402152620) (lf 878307491057238046))) (node (node (node (lf 11208302727) (lf 864777998195752990) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 137998105182220) (lf 1433647) (lf 1433647)) (node (lf 134704738771141) (lf 8560036924712169029644) (lf 134704738771141) (lf 134704738771141)) (lf 1112522164304265398)) (node (node (lf 3288604685) (lf 864785694911365164) (lf 3288604685) (lf 3288604685)) (node (lf 134702322573477) (lf 1107970730551590934) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241755165) (lf 90165322481696) (lf 6241755165) (lf 6241755165)) (lf 3162391)) (node (node (lf 101165137297544) (lf 918834387863830582) (lf 101165137297544) (lf 101165137297544)) (node (lf 1400987) (lf 1130511270421233712) (lf 1400987) (lf 1400987)) (node (lf 15369543845) (lf 9076897063737167347768) (lf 15369543845) (lf 15369543845)) (lf 3539279)) (node (node (lf 88859811084653856798556166) (lf 116556689277012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430036103) (lf 135250333057104) (lf 14430036103) (lf 14430036103)) (lf 132507192090799) (lf 112163272900684)))) (node (node (node (node (lf 1106053) (lf 8456732739) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 85221278220296) (lf 31339370061861) (lf 31339370061861)) (node (lf 1679437) (lf 1130538762238869612) (lf 1679437) (lf 1679437)) (lf 62129722499121)) (node (node (lf 3020136461) (lf 963865983540641832) (lf 3020136461) (lf 3020136461)) (node (lf 131404458746023) (lf 828747553117241358) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076798002144061571270) (lf 78070694543374) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7047159865)) (node (node (lf 10182981046450943836164) (lf 918829986730311726) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93694038668630720082395158) (lf 138005219033120) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843297) (lf 127550328799264) (lf 1843297) (lf 1843297)) (lf 3326247)) (node (node (lf 990878240020267148) (lf 105561572622400) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592311) (lf 138001057972280) (lf 4362592311) (lf 4362592311)) (lf 16577781927) (lf 3211625))) (node (node (node (lf 2483134469) (lf 8265006121918684200988) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 1130522262853320712) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 792708304429383688) (lf 44535523106831) (lf 44535523106831)) (lf 16443662515)) (node (node (lf 1171471) (lf 1080976068271767592) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 1098963530759962638) (lf 7583703081) (lf 7583703081)) (node (lf 15101272277) (lf 792711605111881742) (lf 15101272277) (lf 15101272277)) (lf 1024113)) (node (node (lf 1237015) (lf 1008901982499110958) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1098968476816801819) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 828752496758816804) (lf 1925349) (lf 1925349)) (lf 3424567)) (node (node (lf 2214846493) (lf 8855392030659290234956) (lf 2214846493) (lf 2214846493)) (node (lf 4362543153) (lf 1130531062973005892) (lf 4362543153) (lf 4362543153)) (lf 62129722466349) (lf 3473789))) (node (node (node (lf 1006706695) (lf 7895990176750040891422) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 738675560435449868) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 6051171644292049518604) (lf 5839167571) (lf 5839167571)) (lf 1103514964915290292)) (node (node (lf 2214715405) (lf 123153758814248) (lf 2214715405) (lf 2214715405)) (node (lf 8929043885775664726162) (lf 1130537656821645332) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056403) (lf 792716001010778134) (lf 2056403) (lf 2056403)) (lf 3547567)) (node (node (lf 100615985488007) (lf 954862085505450036) (lf 100615985488007) (lf 100615985488007)) (node (lf 417835) (lf 1130531060959739942) (lf 417835) (lf 417835)) (node (lf 7315693605) (lf 6789194543922755797030) (lf 7315693605) (lf 7315693605)) (lf 3293509)) (node (node (lf 29140078370853) (lf 1080987063388209230) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940565911115702338) (lf 1130534361642156102) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 1080994217999302828) (lf 112155286634531))) (node (node (node (lf 13355835527) (lf 1008893184392675358) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 1130531059214909452) (lf 61026049810471) (lf 61026049810471)) (node (lf 8117540287063797563540) (lf 8707655913298387664908) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7986913369)) (node (node (lf 5436088329) (lf 94566322126892) (lf 5436088329) (lf 5436088329)) (node (lf 134702591025317) (lf 96767425511456) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101304989) (lf 1107975676205760544) (lf 15101304989) (lf 15101304989)) (lf 3440925)) (node (node (lf 1269787) (lf 8265096208204882935862) (lf 1269787) (lf 1269787)) (node (lf 4362575925) (lf 138000521101360) (lf 4362575925) (lf 4362575925)) (node (lf 7047274567) (lf 1098997064119550032) (lf 7047274567) (lf 7047274567)) (lf 3178841)) (node (node (lf 127005875364007) (lf 1080981566769725526) (lf 127005875364007) (lf 127005875364007)) (node (lf 13356277897) (lf 1130533263338471512) (lf 13356277897) (lf 13356277897)) (lf 1080995317913796782) (lf 112163273293900)))) (node (node (node (node (lf 1138823) (lf 963856087935942684) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 1130494775062216712) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 1130538762373087342) (lf 59928551661581) (lf 59928551661581)) (lf 132507192107241)) (node (node (lf 112710479093899) (lf 918834384642424872) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715651726) (lf 891797947900542990) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798002144061472918) (lf 6125057700878335901710) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056427)) (node (node (lf 12147925139) (lf 1008901980485697582) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957927) (lf 792723704772952100) (lf 101717107957927) (lf 101717107957927)) (node (lf 106389051217826615441096736) (lf 1108013059601661984) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3391789)) (node (node (lf 1302559) (lf 963875881695756352) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 1130531062167699512) (lf 8523341879) (lf 8523341879)) (lf 7047274537) (lf 3244397))) (node (node (node (lf 4630814725) (lf 7896161312436369653788) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1130533257969762312) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 6493992579054663139336) (lf 61028197523471) (lf 61028197523471)) (lf 2007157)) (node (node (lf 5301985295) (lf 131948912164904) (lf 5301985295) (lf 5301985295)) (node (lf 132504104607917) (lf 1130494775867523092) (lf 132504104607917) (lf 132504104607917)) (node (lf 1007711) (lf 1098956382189256718) (lf 1007711) (lf 1007711)) (lf 925761)) (node (node (lf 10256777044238822162438) (lf 8264961099116549947444) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3825655861) (lf 1130500274633703462) (lf 3825655861) (lf 3825655861)) (node (lf 1990887) (lf 891802891542118436) (lf 1990887) (lf 1990887)) (lf 3440955)) (node (node (lf 4362346525) (lf 8855446073854818779212) (lf 4362346525) (lf 4362346525)) (node (lf 106115557171377) (lf 1098986071620747332) (lf 106115557171377) (lf 106115557171377)) (lf 110016382146554406048989228) (lf 3473791))) (node (node (node (lf 1543626759) (lf 783713205037154334) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511117) (lf 792718755963994124) (lf 103915728511117) (lf 103915728511117)) (node (lf 16309215443) (lf 738667307118886924) (lf 16309215443) (lf 16309215443)) (lf 8523800663)) (node (node (lf 3288457225) (lf 7895990184446622285868) (lf 3288457225) (lf 3288457225)) (node (lf 64324987297813) (lf 738675561106538518) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956932425629850) (lf 738672807629848598) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326217)) (node (node (lf 12416376981) (lf 1080962874937835572) (lf 12416376981) (lf 12416376981)) (node (lf 1548443) (lf 1130534359494672422) (lf 1548443) (lf 1548443)) (node (lf 16443580645) (lf 891803991053746214) (lf 16443580645) (lf 16443580645)) (lf 3227975)) (node (node (lf 810742502000967812) (lf 131949851967566) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14295867589) (lf 138003205521488) (lf 14295867589) (lf 14295867589)) (lf 69826572574767) (lf 131954482479144))) (node (node (node (lf 1122313) (lf 8265096195010743402526) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 1098963530625744908) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002018649834291348) (lf 9002983962463372509196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986815065)) (node (node (lf 10035389090458612383756) (lf 963864886713696300) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 6936804533563976614036) (lf 138001997414432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826911) (lf 91264834125856) (lf 1826911) (lf 1826911)) (lf 3408159)) (node (node (lf 1286299) (lf 963870384137617462) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 1130531061630828592) (lf 4094074909) (lf 4094074909)) (node (lf 7449927719) (lf 9076861061328427384936) (lf 7449927719) (lf 7449927719)) (lf 3473755)) (node (node (lf 1035927981061849222) (lf 123153759043680) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638143173) (lf 1130538760896692312) (lf 15638143173) (lf 15638143173)) (lf 1974385) (lf 13087260750)))) (node (node (node (node (lf 1335435) (lf 7895981168451274506268) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 1130504670667014152) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306960629901) (lf 6124949611188743929864) (lf 130306960629901) (lf 130306960629901)) (lf 132507124990184)) (node (node (lf 112711552835717) (lf 105558351282216) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622125) (lf 972862741193359374) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973401685) (lf 7305649321597894688782) (lf 5973401685) (lf 5973401685)) (lf 115457101795695841518534718)) (node (node (lf 12147990677) (lf 8265096203806836424750) (lf 12147990677) (lf 12147990677)) (node (lf 101717107859607) (lf 891802896575283236) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101313244) (lf 6494001601647080685604) (lf 15101313244) (lf 15101313244)) (lf 3359023)) (node (node (lf 86441664369572614550798358) (lf 1080969472007602240) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575607) (lf 1130537659237564472) (lf 12953575607) (lf 12953575607)) (lf 131957033582820) (lf 3285391))) (node (node (node (lf 13221568645) (lf 1008892086760243228) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 1130537656016338952) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465229) (lf 8560036922513145774088) (lf 5436465229) (lf 5436465229)) (lf 8389566549)) (node (node (lf 96217938911367) (lf 116556554731560) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 1130512368053829652) (lf 1466419) (lf 1466419)) (node (lf 1810635) (lf 1107966880112705556) (lf 1810635) (lf 1810635)) (lf 3195139)) (node (node (lf 14429642899) (lf 8265006135112823734324) (lf 14429642899) (lf 14429642899)) (node (lf 3825639465) (lf 1130511269750145062) (lf 3825639465) (lf 3825639465)) (node (lf 8929278100447367282850) (lf 1071946878650286116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 319523) (lf 1080976069211586636) (lf 319523) (lf 319523)) (node (lf 106115624304816) (lf 108862053679174) (lf 106115624304816) (lf 106115624304816)) (lf 132507057823949) (lf 878288799225069596))) (node (node (node (lf 4764917767) (lf 7896026205547059920926) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 882790748511567884) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 1044912086343483404) (lf 48933972254741) (lf 48933972254741)) (lf 69826975031351)) (node (node (lf 5436219407) (lf 8264961094718503436332) (lf 5436219407) (lf 5436219407)) (node (lf 93091568025198314593222676) (lf 972862741730230294) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6241820749) (lf 747687700647411744) (lf 6241820749) (lf 6241820749)) (lf 3522835)) (node (node (lf 12416360585) (lf 864791192335286326) (lf 12416360585) (lf 12416360585)) (node (lf 1564827) (lf 1130538757541249062) (lf 1564827) (lf 1564827)) (node (lf 15906676933) (lf 1107982273275887664) (lf 15906676933) (lf 15906676933)) (lf 3457357)) (node (node (lf 8412526040113556504708) (lf 963886876946251860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 138004547862608) (lf 1630279) (lf 1630279)) (lf 69826438291503) (lf 954870335063883822))) (node (node (node (lf 1122439) (lf 1008893186271871006) (lf 1122439) (lf 1122439)) (node (lf 105015240155303) (lf 698139315632504846) (lf 105015240155303) (lf 105015240155303)) (node (lf 65426915254295) (lf 675618011578810382) (lf 65426915254295) (lf 65426915254295)) (lf 958553)) (node (node (lf 12013707411) (lf 810743598760230958) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 127553751547936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8523604055) (lf 1098975073886666784) (lf 8523604055) (lf 8523604055)) (lf 3522847)) (node (node (lf 1286173) (lf 1080963974449463350) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 1130534360165761072) (lf 8389107741) (lf 8389107741)) (lf 16040927463) (lf 3408225)) (node (node (lf 22542605918217) (lf 698134917183275016) (lf 22542605918217) (lf 22542605918217)) (node (lf 127557845958852) (lf 1099005862830047336) (lf 127557845958852) (lf 127557845958852)) (lf 7584211049) (lf 123153624596515))))) (node (node (node (node (node (lf 286725) (lf 123153758814275) (lf 286725) (lf 286725)) (node (lf 31338833174537) (lf 1130484879457419272) (lf 31338833174537) (lf 31338833174537)) (node (lf 127557845942408) (lf 1130534364192292972) (lf 127557845942408) (lf 127557845942408)) (lf 62129722695761)) (node (node (lf 11476787339) (lf 963864884028997672) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 1130494775464869902) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441649815) (lf 792711602964267022) (lf 119311441649815) (lf 119311441649815)) (lf 860249)) (node (node (lf 29139004465157) (lf 819750798149206062) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508503) (lf 135247849324571) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101321431) (lf 1107993268392067104) (lf 15101321431) (lf 15101321431)) (lf 3162407)) (node (node (lf 85837127663780156267462668) (lf 1008911876090347584) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 1130511270958104632) (lf 12685058205) (lf 12685058205)) (lf 16040911047) (lf 3309923))) (node (node (node (lf 1409359877) (lf 8264925057125391384604) (lf 1409359877) (lf 1409359877)) (node (lf 3154485291) (lf 85221278613512) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 9076428662987640897544) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1990771)) (node (node (lf 918828892453707914) (lf 954875276826345512) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583703087) (lf 1071934784021946382) (lf 7583703087) (lf 7583703087)) (node (lf 15101272279) (lf 9002749776382260445198) (lf 15101272279) (lf 15101272279)) (lf 1040481)) (node (node (lf 99516339626117) (lf 963865986091106350) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 1044925283906158628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843843) (lf 8560081973902582349860) (lf 843843) (lf 843843)) (lf 3391797)) (node (node (lf 855771350710796430) (lf 112158508171340) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 138001863278660) (lf 12819226783) (lf 12819226783)) (lf 1941613) (lf 3187075))) (node (node (node (lf 13221666949) (lf 7895981169550786134046) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 698139315498287116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7583965261) (lf 9076861008551869251592) (lf 7583965261) (lf 7583965261)) (lf 134706416615636)) (node (node (lf 95668115988614) (lf 117656200593448) (lf 95668115988614) (lf 95668115988614)) (node (lf 12148170899) (lf 1130531059751780372) (lf 12148170899) (lf 12148170899)) (node (lf 2056415) (lf 9076861015148939018260) (lf 2056415) (lf 2056415)) (lf 3449251)) (node (node (lf 14429905047) (lf 7896161325630509187124) (lf 14429905047) (lf 14429905047)) (node (lf 12953526453) (lf 972868789379727398) (lf 12953526453) (lf 12953526453)) (node (lf 7047258149) (lf 9076843009546522525732) (lf 7047258149) (lf 7047258149)) (lf 3195205)) (node (node (lf 1400995) (lf 1080981565829988430) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 1062958374113345606) (lf 1614019) (lf 1614019)) (lf 8855504637150434525356) (lf 963857187447529502))) (node (node (node (lf 13355786375) (lf 864777998329970718) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 972862741059141644) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311307415701) (lf 6789194529629104635916) (lf 119311307415701) (lf 119311307415701)) (lf 135805122822326)) (node (node (lf 5436088333) (lf 7896125292435443646508) (lf 5436088333) (lf 5436088333)) (node (lf 103916265447589) (lf 90170355646496) (lf 103916265447589) (lf 103916265447589)) (node (lf 8389369885) (lf 972867685371379744) (lf 8389369885) (lf 8389369885)) (lf 3277079)) (node (node (lf 118757323341960) (lf 963870381587415094) (lf 118757323341960) (lf 118757323341960)) (node (lf 2056363) (lf 891809493645049904) (lf 2056363) (lf 2056363)) (node (lf 1892455) (lf 9076861041537218084932) (lf 1892455) (lf 1892455)) (lf 3244369)) (node (node (lf 88859811120682653817520134) (lf 1008923972597448790) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 138005219033168) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507192058031) (lf 954875276826345507)))) (node (node (node (node (lf 1138821) (lf 13087260796) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 738675560167014408) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 1099009161364930670) (lf 59928820162629) (lf 59928820162629)) (lf 7584161873)) (node (node (lf 5167620109) (lf 1080959575597105192) (lf 5167620109) (lf 5167620109)) (node (lf 131403384938639) (lf 1130504671069667342) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191327264458147414166) (lf 1044913185855111182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1024123)) (node (node (lf 10182981059645083369476) (lf 8855355985369596788782) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407855654) (lf 747687700647411739) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288977) (lf 135247849717792) (lf 6510288977) (lf 6510288977)) (lf 3375401)) (node (node (lf 990895282651873428) (lf 8265096213702441074752) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 972878684984377400) (lf 4362592303) (lf 4362592303)) (lf 15503777959) (lf 3309929))) (node (node (node (lf 4630618117) (lf 7896125283639350624284) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 1044920334828765192) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806735) (lf 74772159660040) (lf 61028331806735) (lf 61028331806735)) (lf 16577880275)) (node (node (lf 2080497675) (lf 112158508154920) (lf 2080497675) (lf 2080497675)) (node (lf 106114751783085) (lf 1130537656418992142) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777877) (lf 9002803819577788989454) (lf 1777877) (lf 1777877)) (lf 1024097)) (node (node (lf 47832447049751) (lf 1080959576402952238) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 1098968479434702884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 7969822192339821985828) (lf 1990885) (lf 1990885)) (lf 3473719)) (node (node (lf 53328528793629) (lf 954875279510765644) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362543137) (lf 1062957274601717828) (lf 4362543137) (lf 4362543137)) (lf 68726792233005) (lf 3383707))) (node (node (node (lf 1543577607) (lf 8264925058224903012382) (lf 1543577607) (lf 1543577607)) (node (lf 103915728511141) (lf 747674506507804684) (lf 103915728511141) (lf 103915728511141)) (node (lf 5704933395) (lf 6493893502061884063756) (lf 5704933395) (lf 5704933395)) (lf 134705476960436)) (node (node (lf 3288457229) (lf 131949717749800) (lf 3288457229) (lf 3288457229)) (node (lf 1482805) (lf 1107970730417373204) (lf 1482805) (lf 1482805)) (node (lf 1728667) (lf 891795194289324054) (lf 1728667) (lf 1728667)) (lf 3178761)) (node (node (lf 118209782210711) (lf 963869284625989684) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558540946620442) (lf 1062940781927301158) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7852564549) (lf 8560081975002093977638) (lf 7852564549) (lf 7852564549)) (lf 3342661)) (node (node (lf 88255274378863047984037892) (lf 123153624596558) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953868503918561476612) (lf 1130537660177088582) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1957999) (lf 112163272884264))) (node (node (node (lf 11208417415) (lf 1080950779504345118) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 1062934733606715404) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002018649834406036) (lf 9002803818478277361676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 974953)) (node (node (lf 5436219401) (lf 8265096202707324796972) (lf 5436219401) (lf 5436219401)) (node (lf 134702591025301) (lf 138000520839200) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832804045) (lf 792724797103849504) (lf 14832804045) (lf 14832804045)) (lf 3473693)) (node (node (lf 237595) (lf 954863184882860086) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 972874286937866288) (lf 4362575917) (lf 4362575917)) (node (lf 7047274535) (lf 1108015258624950352) (lf 7047274535) (lf 7047274535)) (lf 3277145)) (node (node (lf 819750800901554310) (lf 117656200904790) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638143175) (lf 1071975468972752984) (lf 15638143175) (lf 15638143175)) (lf 131957436268718) (lf 117653516173347)))) (node (node (node (node (lf 1335431) (lf 1008892084880736284) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 792718755695558664) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 1108019656671526939) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507192107185)) (node (node (lf 112711552835723) (lf 963870381587218472) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 1130512367651176462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 6493992582353198022670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389566573)) (node (node (lf 14295408787) (lf 1080959575597367342) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669491) (lf 1130500274499485732) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709958095064) (lf 1108015258624950304) (lf 123709958095064) (lf 123709958095064)) (lf 3440941)) (node (node (lf 18144022421519) (lf 963875881829974080) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 1130533261190987832) (lf 4228243487) (lf 4228243487)) (lf 13282160193960349040680) (lf 3309933))) (node (node (node (lf 9463472261) (lf 8855401011470265925660) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 1071941932593037320) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465358) (lf 738665111048454152) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389566579)) (node (node (lf 43433863536651) (lf 8322138152) (lf 43433863536651) (lf 43433863536651)) (node (lf 105564995961004) (lf 1130500273425743892) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825608356753915930) (lf 9076861011850404134926) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 794689)) (node (node (lf 10256777044239291965446) (lf 819754096549871668) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362543159) (lf 828753601303609382) (lf 4362543159) (lf 4362543159)) (node (lf 1892547) (lf 972867685371740196) (lf 1892547) (lf 1892547)) (lf 3473723)) (node (node (lf 6509830173) (lf 1008918475039309900) (lf 6509830173) (lf 6509830173)) (node (lf 869299194305118384) (lf 1130537660042870852) (lf 869299194305118384) (lf 869299194305118384)) (lf 132507057873101) (lf 3506559))) (node (node (node (lf 2617368583) (lf 8264952079822667284510) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577741) (lf 1130500272888872972) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 747674506507845644) (lf 14430134419) (lf 14430134419)) (lf 8523800631)) (node (node (lf 5435940873) (lf 8264925065921484406828) (lf 5435940873) (lf 5435940873)) (node (lf 93089501971846011145191444) (lf 792718756635082774) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510321741) (lf 8560027923010472411158) (lf 6510321741) (lf 6510321741)) (lf 3408145)) (node (node (lf 12416376969) (lf 1080962875072053300) (lf 12416376969) (lf 12416376969)) (node (lf 2056381) (lf 1098969578946330662) (lf 2056381) (lf 2056381)) (node (lf 15638241477) (lf 9076861025044543668262) (lf 15638241477) (lf 15638241477)) (lf 3260743)) (node (node (lf 1026919682631049378) (lf 8456732750) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15369609413) (lf 127553751547984) (lf 15369609413) (lf 15369609413)) (lf 62129856700463) (lf 13087244328))) (node (node (node (lf 2751537159) (lf 8855401012569777553438) (lf 2751537159) (lf 2751537159)) (node (lf 91277957943850287122137102) (lf 1130537656284774412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 9076861010750892507148) (lf 1761367) (lf 1761367)) (lf 7986815033)) (node (node (lf 1543675923) (lf 1008900882853265452) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 10402529312) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510338135) (lf 1107976775717404704) (lf 6510338135) (lf 6510338135)) (lf 3440927)) (node (node (lf 1302683) (lf 963870384271835190) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 1062946279485440048) (lf 8389107765) (lf 8389107765)) (node (lf 7986798663) (lf 9076870070726705397868) (lf 7986798663) (lf 7986798663)) (lf 3490139)) (node (node (lf 8486322024707295297670) (lf 131949852065904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564237449) (lf 1062977065811017832) (lf 14564237449) (lf 14564237449)) (lf 62129856946281) (lf 963886874261880867)))) (node (node (node (node (lf 1597579) (lf 8264916049926136627228) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 882790748243132424) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472097464516) (lf 6493884492663606050824) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1085498367919587504)) (node (node (lf 112711552966797) (lf 1008911876090232872) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719405) (lf 1044920335231418382) (lf 3288719405) (lf 3288719405)) (node (lf 6510288983) (lf 738668409583337486) (lf 6510288983) (lf 6510288983)) (lf 1040509)) (node (node (lf 14295474325) (lf 8855392014166615818286) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669479) (lf 1130512369127571492) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101313240) (lf 747687703466000420) (lf 15101313240) (lf 15101313240)) (lf 3408175)) (node (node (lf 86441664369572614550798350) (lf 1080969472141819968) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953575599) (lf 1130538758749208632) (lf 12953575599) (lf 12953575599)) (lf 1925227) (lf 3309935))) (node (node (node (lf 10000375941) (lf 1008892086894460956) (lf 10000375941) (lf 10000375941)) (node (lf 59927477723173) (lf 1107970729612066824) (lf 59927477723173) (lf 59927477723173)) (node (lf 62128917192783) (lf 792708306576998408) (lf 62128917192783) (lf 62128917192783)) (lf 8389566517)) (node (node (lf 783713206178758790) (lf 116556688949288) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691421747) (lf 85222083919892) (lf 3691421747) (lf 3691421747)) (node (lf 2056413) (lf 7231862348601457147924) (lf 2056413) (lf 2056413)) (lf 3219847)) (node (node (lf 10671546503) (lf 864790092823658548) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 891803996086911014) (lf 4362543145) (lf 4362543145)) (node (lf 1876069) (lf 1098968476817162276) (lf 1876069) (lf 1876069)) (lf 3375425)) (node (node (lf 352291) (lf 112158642765900) (lf 352291) (lf 352291)) (node (lf 106115624272048) (lf 138001997496390) (lf 106115624272048) (lf 106115624272048)) (lf 132507057823917) (lf 878307490923020316))) (node (node (node (lf 4765048839) (lf 8264961087021922041886) (lf 4765048839) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 1130511268005314572) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 64327403610133) (lf 1098955282677235724) (lf 64327403610133) (lf 64327403610133)) (lf 135805928259798)) (node (node (lf 2214699017) (lf 819749698503360556) (lf 2214699017) (lf 2214699017)) (node (lf 101716973740197) (lf 1044920335768289302) (lf 101716973740197) (lf 101716973740197)) (node (lf 8389369941) (lf 828752495148040224) (lf 8389369941) (lf 8389369941)) (lf 3178773)) (node (node (lf 14563844233) (lf 864791192469504054) (lf 14563844233) (lf 14563844233)) (node (lf 2056383) (lf 828759098861748272) (lf 2056383) (lf 2056383)) (node (lf 15906676901) (lf 9076861030542101807152) (lf 15906676901) (lf 15906676901)) (lf 3490125)) (node (node (lf 1368103) (lf 1008922873085821012) (lf 1368103) (lf 1368103)) (node (lf 12027664488512300269574) (lf 130852286480464) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 69826438094895) (lf 1008911876090257472))) (node (node (node (lf 1122437) (lf 1008893186406088734) (lf 1122437) (lf 1122437)) (node (lf 97318524477583) (lf 85221680873486) (lf 97318524477583) (lf 97318524477583)) (node (lf 65426781003799) (lf 6051207674188580175886) (lf 65426781003799) (lf 65426781003799)) (lf 958521)) (node (node (lf 14161436819) (lf 810743598894448686) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 138004279394336) (lf 1499191) (lf 1499191)) (node (lf 6376054815) (lf 1107982273275625504) (lf 6376054815) (lf 6376054815)) (lf 3178789)) (node (node (lf 18143888187405) (lf 1080963974583681078) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559221) (lf 1098975076504469552) (lf 12953559221) (lf 12953559221)) (lf 16577798375) (lf 3514795)) (node (node (lf 57727112241189) (lf 1130480481410842632) (lf 57727112241189) (lf 57727112241189)) (node (lf 118760544960648) (lf 1130537662458789992) (lf 118760544960648) (lf 118760544960648)) (lf 62129856913489) (lf 123156242071648))))) (node (node (node (node (node (lf 286739) (lf 123158389571680) (lf 286739) (lf 286739)) (node (lf 57728185999399) (lf 698140414741495816) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302231115) (lf 1130537662727225452) (lf 5302231115) (lf 5302231115)) (lf 62129722695729)) (node (node (lf 7453250302387237781643) (lf 1008900880973791272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 792718756098211854) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415255) (lf 828740400520101902) (lf 135804250415255) (lf 135804250415255)) (lf 860217)) (node (node (lf 46732801187861) (lf 8265006131814288850990) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 135250333057056) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101321375) (lf 1044943972181000224) (lf 15101321375) (lf 15101321375)) (lf 3211559)) (node (node (lf 103914386137229) (lf 1080969471202017344) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 1130512370469748792) (lf 12684992669) (lf 12684992669)) (lf 16040911015) (lf 3342691))) (node (node (node (lf 2483101701) (lf 8264952078723155656732) (lf 2483101701) (lf 2483101701)) (node (lf 3154468875) (lf 137997836746760) (lf 3154468875) (lf 3154468875)) (node (lf 1062970472097415308) (lf 639585916024897544) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7986913395)) (node (node (lf 7527046286980775231620) (lf 963882476215304232) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288703017) (lf 1071941932995690510) (lf 3288703017) (lf 3288703017)) (node (lf 1777879) (lf 9076536752677232869390) (lf 1777879) (lf 1777879)) (lf 1040449)) (node (node (lf 117110136348821) (lf 963865986225324078) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 1062939682415673380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106994141370981130044981282) (lf 9002803831672416895012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424565)) (node (node (lf 999903581552459926) (lf 112158642389068) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 1130522266879852612) (lf 1581121) (lf 1581121)) (lf 68727060930667) (lf 3219847))) (node (node (node (lf 13221798021) (lf 8264916051025648255006) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 1130484879725854732) (lf 97318390292645) (lf 97318390292645)) (node (lf 7584096337) (lf 9076897037348888281096) (lf 7584096337) (lf 7584096337)) (lf 134706416615604)) (node (node (lf 783713206178758790) (lf 1080987063388209192) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282388627) (lf 1130533258775068692) (lf 12282388627) (lf 12282388627)) (node (lf 1826971) (lf 738672804677025814) (lf 1826971) (lf 1826971)) (lf 3482023)) (node (node (lf 100615985488019) (lf 8265096207105371308084) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897460) (lf 1130522264866586662) (lf 105565532897460) (lf 105565532897460)) (node (lf 7852630117) (lf 9076861023945032040484) (lf 7852630117) (lf 7852630117)) (lf 3227973)) (node (node (lf 1466531) (lf 117656066375758) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1130533262130511942) (lf 1630403) (lf 1630403)) (lf 1080994218401956012) (lf 1008895937332641822))) (node (node (node (lf 10134610055) (lf 8265060166213724373022) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060967) (lf 1130522263121756172) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704470204565) (lf 792710505600253964) (lf 134704470204565) (lf 134704470204565)) (lf 974965)) (node (node (lf 5436219405) (lf 8265060173910305767468) (lf 5436219405) (lf 5436219405)) (node (lf 134702859493557) (lf 91262015504411) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101305045) (lf 1044925280483049504) (lf 15101305045) (lf 15101305045)) (lf 3375389)) (node (node (lf 118759605059720) (lf 1080963973643878454) (lf 118759605059720) (lf 118759605059720)) (node (lf 2056347) (lf 1130512369932877872) (lf 2056347) (lf 2056347)) (node (lf 7449944167) (lf 9076861042636729712710) (lf 7449944167) (lf 7449944167)) (lf 3424597)) (node (node (lf 88859811120685952352403462) (lf 1008923972731666518) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564253893) (lf 1044953871208480856) (lf 14564253893) (lf 14564253893)) (lf 131957436268774) (lf 1080976073842098252)))) (node (node (node (node (lf 1204357) (lf 7084261378811794538524) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 747672307484549128) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 1130537662861443182) (lf 44535388872717) (lf 44535388872717)) (lf 7584161841)) (node (node (lf 5167751181) (lf 918833285130780712) (lf 5167751181) (lf 5167751181)) (node (lf 7010555477762724118670) (lf 882790748645785614) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061571222) (lf 1098956382188863502) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1040507)) (node (node (lf 10182981059645553156100) (lf 954858784151945262) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 93696104730989123407855638) (lf 747687708499165220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287299617) (lf 1098997064119549984) (lf 53332287299617) (lf 53332287299617)) (lf 3457321)) (node (node (lf 990895282651873420) (lf 954868682440998976) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309039) (lf 1130522266074546232) (lf 4228309039) (lf 4228309039)) (lf 9076870068535266164902) (lf 3342697))) (node (node (node (lf 2483200005) (lf 8265060165114212745244) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 1130531058946473992) (lf 11745452171) (lf 11745452171)) (node (lf 61028197556295) (lf 1098953083653980168) (lf 61028197556295) (lf 61028197556295)) (lf 16577880243)) (node (node (lf 3154370575) (lf 112158642372648) (lf 3154370575) (lf 3154370575)) (node (lf 132503030849709) (lf 738675560972320788) (lf 132503030849709) (lf 132503030849709)) (node (lf 1843417) (lf 9076590795872761413646) (lf 1843417) (lf 1843417)) (lf 1024065)) (node (node (lf 10256632915856606773254) (lf 1080959576537169966) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1515577) (lf 1107975678689460260) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 8560118002699601379364) (lf 1876163) (lf 1876163)) (lf 3359035)) (node (node (lf 4362346527) (lf 8855401037858544992332) (lf 4362346527) (lf 4362346527)) (node (lf 96716463925156082222497824) (lf 1130533261996294212) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 110016824881924623630630988) (lf 3408255))) (node (node (node (lf 2617319431) (lf 8855220868584682405918) (lf 2617319431) (lf 2617319431)) (node (lf 97318390243469) (lf 747682759690207244) (lf 97318390243469) (lf 97318390243469)) (node (lf 16309199059) (lf 639588118269378572) (lf 16309199059) (lf 16309199059)) (lf 8523800691)) (node (node (lf 5435940877) (lf 131949851967528) (lf 5435940877) (lf 5435940877)) (node (lf 64324987412501) (lf 1130538756333289492) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056395) (lf 1107967979624333334) (lf 2056395) (lf 2056395)) (lf 3211529)) (node (node (lf 7896026205551422750854) (lf 1008905280899776564) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 1130533259983028262) (lf 1564861) (lf 1564861)) (node (lf 6778560549) (lf 9076590809066900946982) (lf 6778560549) (lf 6778560549)) (lf 3162439)) (node (node (lf 88255274414891845003001860) (lf 123153758814286) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940561512599404548) (lf 1130538759688732742) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 62129856929839) (lf 116561319460904))) (node (node (node (lf 13356032135) (lf 86869740732446) (lf 13356032135) (lf 13356032135)) (node (lf 91276186993368266130636814) (lf 1130533258238197772) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9002984002601856041108) (lf 9076590794773249785868) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 974937)) (node (node (lf 5436219425) (lf 8265105209906579554348) (lf 5436219425) (lf 5436219425)) (node (lf 134702859460773) (lf 101165472088096) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832803997) (lf 828753594659684384) (lf 14832803997) (lf 14832803997)) (lf 3490077)) (node (node (lf 253979) (lf 8265105215404137693238) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 1130522265537675312) (lf 4362575901) (lf 4362575901)) (node (lf 7986864231) (lf 1108019656671526992) (lf 7986864231) (lf 7986864231)) (lf 3391835)) (node (node (lf 1035927981531652258) (lf 1080987064193646688) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14564253833) (lf 1130534362850115672) (lf 14564253833) (lf 14564253833)) (lf 131957436235950) (lf 131948912164899)))) (node (node (node (node (lf 1597575) (lf 85770228793372) (lf 1597575) (lf 1597575)) (node (lf 31339370061833) (lf 1130500272620437512) (lf 31339370061833) (lf 31339370061833)) (node (lf 130305886871693) (lf 1130538762775740532) (lf 130305886871693) (lf 130305886871693)) (lf 132507192074417)) (node (node (lf 95118293049477) (lf 1008906378532012072) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 85221681266702) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 6789140487533087719438) (lf 1777753) (lf 1777753)) (lf 114852565098911132447113276)) (node (node (lf 99516339626131) (lf 95665833754670) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 828752501791981604) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709958095064) (lf 1108016358136594464) (lf 123709958095064) (lf 123709958095064)) (lf 3457325)) (node (node (lf 34636696838159) (lf 1008911877969543232) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 1071957876786708536) (lf 8523341871) (lf 8523341871)) (lf 16175145191) (lf 3162479))) (node (node (node (lf 10000343173) (lf 963856090486456348) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1130534357481406472) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 9076536749378697986056) (lf 53331750412365) (lf 53331750412365)) (lf 7852679221)) (node (node (lf 43433863667727) (lf 8456355880) (lf 43433863667727) (lf 43433863667727)) (node (lf 131953275027628) (lf 1130504671472320532) (lf 131953275027628) (lf 131953275027628)) (node (lf 1827037) (lf 9076897040647423164430) (lf 1827037) (lf 1827037)) (lf 3162371)) (node (node (lf 10671546515) (lf 819754096684089396) (lf 10671546515) (lf 10671546515)) (node (lf 3825655849) (lf 1130504672680280102) (lf 3825655849) (lf 3825655849)) (node (lf 1892515) (lf 1044925280483409956) (lf 1892515) (lf 1892515)) (lf 3506491)) (node (node (lf 6510092321) (lf 1008918475173527628) (lf 6510092321) (lf 6510092321)) (node (lf 869299194305118384) (lf 1107993270875504708) (lf 869299194305118384) (lf 869299194305118384)) (lf 132507057873069) (lf 3539327))) (node (node (node (lf 4764852231) (lf 810734802667208734) (lf 4764852231) (lf 4764852231)) (node (lf 103915460010125) (lf 828747552983023628) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 792710503452639244) (lf 1744981) (lf 1744981)) (lf 7986667575)) (node (node (lf 3288604687) (lf 8264952087519248678956) (lf 3288604687) (lf 3288604687)) (node (lf 93091568025198314593337380) (lf 1130511268676403222) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389402717) (lf 9076861016248450646038) (lf 8389402717) (lf 8389402717)) (lf 3457297)) (node (node (lf 14563860617) (lf 98964503232564) (lf 14563860617) (lf 14563860617)) (node (lf 1564851) (lf 1130537658029604902) (lf 1564851) (lf 1564851)) (node (lf 15638241445) (lf 9076897053841562697766) (lf 15638241445) (lf 15638241445)) (lf 3293511)) (node (node (lf 1026915284114751620) (lf 8855401042256591503444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758931077) (lf 138004279394384) (lf 13758931077) (lf 13758931077)) (lf 69826438324271) (lf 13087260712))) (node (node (node (lf 2751537157) (lf 963857189998084126) (lf 2751537157) (lf 2751537157)) (node (lf 97318524510375) (lf 1107970729880502284) (lf 97318524510375) (lf 97318524510375)) (node (lf 65426915254343) (lf 9076897039547911536652) (lf 65426915254343) (lf 65426915254343)) (lf 7986683961)) (node (node (lf 82814444134824463330082835) (lf 1008900882987483180) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424759956) (lf 118757658394656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510338079) (lf 891809487940616224) (lf 6510338079) (lf 6510338079)) (lf 3473695)) (node (node (lf 1269907) (lf 1008906380411404342) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 1130533260654116912) (lf 4094009373) (lf 4094009373)) (lf 7986798631) (lf 3539291)) (node (node (lf 26940786663461) (lf 85221681618958) (lf 26940786663461) (lf 26940786663461)) (node (lf 15637979273) (lf 1130533264412213352) (lf 15637979273) (lf 15637979273)) (lf 62129856946257) (lf 116561319788628)))) (node (node (node (node (lf 7158066364012550996100) (lf 774704906136551452) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 89462576903014139050622984) (lf 1130511267736879112) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 990904631520952460) (lf 630578719991365640) (lf 990904631520952460) (lf 990904631520952460)) (lf 132507124990128)) (node (node (lf 774704907278172292) (lf 105561438289960) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622121) (lf 1130531059349127182) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549291054346977364) (lf 7969732108252646506510) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 8523849825)) (node (node (lf 12147925125) (lf 954858786836348974) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669463) (lf 90170356006948) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101296856) (lf 9076545771971115532324) (lf 15101296856) (lf 15101296856)) (lf 3457327)) (node (node (lf 86441664369572064459407374) (lf 105561572999232) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 891820488761327684) (lf 12953575583) (lf 12953575583)) (lf 7449976939) (lf 3482023))) (node (node (node (lf 11074117765) (lf 85770363699228) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 1130538755527983112) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223439) (lf 8560081958509419560968) (lf 6510223439) (lf 6510223439)) (lf 7852564533)) (node (node (lf 86871016292486) (lf 1008923970718318632) (lf 86871016292486) (lf 86871016292486)) (node (lf 7717953587) (lf 137998642053140) (lf 7717953587) (lf 7717953587)) (node (lf 1810587) (lf 738671708118220820) (lf 1810587) (lf 1810587)) (lf 3260675)) (node (node (lf 12282224791) (lf 864790092957876276) (lf 12282224791) (lf 12282224791)) (node (lf 106115288719541) (lf 1130512369261789222) (lf 106115288719541) (lf 106115288719541)) (node (lf 7315726437) (lf 1107975676206120996) (lf 7315726437) (lf 7315726437)) (lf 3408193)) (node (node (lf 417827) (lf 963886874261880910) (lf 417827) (lf 417827)) (node (lf 106115490054320) (lf 1130522267014070342) (lf 106115490054320) (lf 106115490054320)) (lf 132507057627309) (lf 963856087935901724))) (node (node (node (lf 9597689991) (lf 819742001921966110) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488486564) (lf 1130512367516958732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 64327135043605) (lf 1107962482066194444) (lf 64327135043605) (lf 64327135043605)) (lf 135805928259766)) (node (node (lf 3288440841) (lf 8265006130714777223212) (lf 3288440841) (lf 3288440841)) (node (lf 101716973740181) (lf 1130531059885998102) (lf 101716973740181) (lf 101716973740181)) (node (lf 6241820701) (lf 882795691481792544) (lf 6241820701) (lf 6241820701)) (lf 3195157)) (node (node (lf 14564139157) (lf 7896125297933001785398) (lf 14564139157) (lf 14564139157)) (node (lf 1466523) (lf 1130504673351368752) (lf 1466523) (lf 1466523)) (node (lf 16443547845) (lf 9076897059339120836656) (lf 16443547845) (lf 16443547845)) (lf 3408207)) (node (node (lf 30239724216359) (lf 1080980467123880020) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736546106338197510) (lf 138004682096720) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 110621361578709332567834702) (lf 107215269625920))) (node (node (node (lf 1138699) (lf 1080950780309930014) (lf 1138699) (lf 1138699)) (node (lf 131403519221927) (lf 738675560569667598) (lf 131403519221927) (lf 131403519221927)) (node (lf 65426780905495) (lf 9076473702282449567758) (lf 65426780905495) (lf 65426780905495)) (lf 7852597337)) (node (node (lf 7748434236364146507923) (lf 7896026214343152943150) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 129752774836256) (lf 31339772796967) (lf 31339772796967)) (node (lf 8523604047) (lf 891813885987192864) (lf 8523604047) (lf 8523604047)) (lf 3195173)) (node (node (lf 85835946946058649289785356) (lf 100064014860342) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559213) (lf 1130537658700693552) (lf 12953559213) (lf 12953559213)) (lf 15638257863) (lf 3162467)) (node (node (lf 31339370061863) (lf 698136016694919176) (lf 31339370061863) (lf 31339370061863)) (node (lf 127556637982856) (lf 1108013062084804712) (lf 127556637982856) (lf 127556637982856)) (lf 62129856913457) (lf 123153624596547))))))
set_option maxRecDepth 524288 in
private def p22721 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x395e0dd857903c937762c08ddc9c5300a41f98d309c3715f42bc81bb07861b3c36986d11c361e9c39d87790c2e1e043ac87091a7638a42cf86250a4d38a61e181bb0af207941f082fd08ea198a70dc57903760f0c36786d30da21e9c39d87790f021d6438483e103c611d413186630a7218942f585270e0b167c69d4603878615d423b83e084a709fc6ed423f84a608fc61a868507ea34d211fcce31a7201240688c9d00d201ac0338d1d047e34cc10487050f4a1e243014705878606ec66987050e9e386c71883e105fa34fc70bc4750cc138560dd8e1484a734e40248d311c2e30d40148ce301a23274034806b1a3a08fc1048e290c050926129824906d139566d987509ca319e469e4e1780ca34cc02f8c9d00c6347411f8d390092385c1038e511a55394e3368d3e9ca301240328d3300c608fc0308cd300be3274727cce3032a392a726c7790e11392e0b0815b1a6a32fc23c80f502613926261841c9c2f06ec70b86038c0616521e7c2550146102c20c8d3100520f3a723c00b002614fc7234e4584aa3912723cd390a8609546988e458832028a721c5390be1390667f87889c7f338c07cc025197e03e40148d31078a38bc0108b21163e03a40688d21193a020c00f81c7038a061c1b481a1050238220c3c253030e383a71ec26703c538ee0dd856d0a4d124e1e0854d08b20f42248c4910982124a71cc45b07a138de1e0805b08fe38d67158e2d9c5a04ca719c04d0266000c03c4e3186123882717c02700463182098c3c307c204c4716c2fb0ea938ae2ba847f07c138a63c68e2780f20cae3bc86d086530ca41ab832a9c4b00d47034e2380a606540984e218376386a70fc1bb040a078c70ecde900f1386e2b6805903c90bee3cd86e485f30bec1a882f88ef701bc3bd464d838200fc0e946498952145a2e5c64d0a5a19222e3c5cb0a56171a3d5c7ab0e2f1e7c38b4e198c7a19044c74e178f121e9470ac7050e9e078c0598dee9c2708941394e118ac6076a707c083013d383631486469bff0e841914cb1888202cc2ea8cb09aa7110422384451341313e1cf83b8847f15ac2b68d52839b06e4015823f039931366268dff189e038c6554e0b81060302704c0830179381e04180a29b2b36541b4862f05951996314864a8cc3198429986649c0b0e7c1dd4ad1873a2b423dbc9990a3f1a744cb451d8a3e12dc28e47398f6e0d343a087389c071ec4395c7a30e55063e0b9818e9c03141c28b4dff81ae032c6334dfd810602826fdc17902e602826fcc083017d313606c80e501de31326fbc30303c937d61ce83b49be7098c2f54df1802a14ea6f7c57907bf0f0c1ef4ded878601741f04deb8386161c29d4de98bde1b326f3c58700c607c26f2c0e701da30926f1c7a70d9d37862ca81e31bbf17bc3c44d998e9e1e943664d0b8c762b2a3b3c7a30ecd18b629d86910c5a134a683c57b0b3534061e083ce99ff1e943a74cf7897e134420f4cf383720732678c0dd01d603a46334af7960e2bdc3398afa81530f042a183ce814b029400680a89997110c0d880f28eff0e8c3bf4cc989da0f4c20f4c8982de0e5405b819c834f05d40d34ad184560ab414949f18d8a1bd21dfc6ab0d3a27c21dec1c10072158417581d8869f0efc1a783bc8d7b002435e86ba83eb0ab46cc40c5809a013c028804b0092037406f80c51912333467b8cf104fa070c6ed8d0703ea162c684867519fe0c6c0f641f59bb6341c0e18ddd03ea33fc19086751a110f962a281cc818b037c06e804d009e012c02483c719e62b4463d8cc9199609f42c680c507ca36fc28483a3034d33ce06f80dd01c2013c025804919f2322c679827d0b1a376c6df8ddd1a160c8468086751a1937760e1831b03e5376e0e1858103e1376616483689baf0f140e08047003d37563d386de8f2f1e943cb4dd395522a9c2694dd18ef21d2a37fc7a70dfd373e31486628e07120c33146c38d861c0a043c179010d09de13d827706d11db63cd876c9b9b36945434dcb8b46179a6e4c58b03e535e62758d7882430e1c0c64115822a048400f418d89de06326e3c4ed08d537162c48dc3878e0f926e0c3c70b1a0f926d8c1731b6136fe0e1858d03e936f61c083ba9b5f05cc6d74dbb8e921b863cd86e09b730f3c3b485ae8f271e843c94db78c5219126dac9ef0b7e23d26d9c7a70e891dee2c681f28ed31e4c3d087468ec31b643bd46c78d8e1d82389c7a90e251b1636287689b6313c46d7c381031d36b63a587790e0136ae1bf8d929af713c46bd4da98e4e1e8c3754d7d9afa1d0a6d3c7450f4e1e2a6d2c17502f202fa6d1c22b05213686294865e9b3f14cc29c85e69b3b14a429585e69b37160c32f4d9986fe0ed26cbc3451afd36560e281c706d1364e11582608dd31c143d2874285bf059416f81668db31ea437446c98d921b62392c7a90e49364631486489b1f0b0c6c6c22b07060da26c5c385023635da3bfc175027e069a391c6fd0bdf1e9438245ed8bda14c42f740c38186004c06246cb8d961c8a35cc6b90efe149a6c4c2731b0f1ecc38fc79f0e3d1c6e3d6871a9b0b03e400f41a982ea06a26c1c05f017d1cf639e86f18f5a1bc26c0c7b50df31df437c4d7f86fa0ed26bec7a50efd35ee0b9809d1af30e1c0c746ef8d921bba36ac16d0116060c07986e90f521b520c6c173023a06326bbc1730319) (ReplayFast.packedGroup 6 0x34cc66984890af211e41e1805b07c21d3c3d2876b0ea21e9c36f815b1c9632fc67180f50062116c08581ad093d12266998d3519a611e402d8d3700ee30d41e18d1d038616040f9815b05fa0c7465f8d3f01ea38d21a3c02d01ea116c0be810a863315f42cd42799c123272129c3f91cb903e6018845b01ea0f4409987430f4a1b8a03bcd37063203e403b825307d20fb46988d350a9234e47408e6684a7398c291852104f2347402780790da21de438481e31cd2094a13cc1c30ef60c7413c43199a56338c03b80f90a4a398c06880e9193a348418c853700f2347436887790e120d1c18a8cd3091234fa292c2170a4a3482244ce630afe148c290848907d234c42a68d3d0c52198c17e83211a3a013c70e81e48a4b15fc29e8e8704a70fa412943478a46148416fc30103c903e603b80f91d2634741028d2b19c6034406e8c9d18c20b7c69a8e671a6a34cc028853d0a4201cc2be8e811a720ff42a38d3d0c5239e465f834719a60c7c32f42df840a34ac699805105be396a129c2531a710d1e23c80f51c3604c216fce811a720fcc129c5491a6103e6699805100ee14f42908e8f04a6000c7178e2905be34d468e8ce301a203e464e8cd31c2e11e469f81310afa3a4216fce291a6a00a469882df1d1634fa129c05100ee148403c83470da6347439d8ddb0eb2094a1d9c6031c9a0c521a3c05100f21b343d28e15193a3a6404185748633013c0258e3f1a390c560dd8df685cf032463042df8afa01440e181f31bb60bf4190825319a61d3c3aa84790f4a1e6c36686e51c6501de03b85748503167c2d940778aaa01dc13cc3ed1d1101de292855507d234c47498d1d040234841028d2b00ee01d40398e8107da34e469a8e5f0e961de43c2870904f23962124c3150632092213cc57f16422c7c14083b30762382c13c8369062a36e2140c08307da0fa469883c10afe06ec705826305020a0c13c8d3b0ae6167c38281e705fa0d1c33182e709120b7a2aac5251d2634741028d2b00ee01d467180d1193a155469f8e851a66396e69f8e1702b2334a70bc579078606ec184847f1c561d5c3aa87790f361c2437281e7026a098c0c98e088aab020c69982011a42081469580730afa3a0469c8e171a6a396c2aa86171d360ac40604e9b9d0234e469d859f040a34ac18f857d01060f0c1008d21068e3a6c14082791b720b9a2aac59b0aaa0ff2173cb21163e09241b482b90be60b9a74dce090282198272dc57d0af20f0c0dd8cd31cb611e41f087510f4e1e04382865e9c2f081469581591d0234e42be82011a4208146958b21163e334c72d8e1707660ec470582791d39385e7408d390afa020c2bc83c3040234841028d2b16422c7c1a3815f197e03d470b8281050609e469d859f1d360ae42f982e71d3b0da46dcc62f0cbd0b9e1c282e7014a027c69e840b00821a546dc8d309d3715f46c6862f094e198a70bce090326385c0984e5b81062c8458f82fd062a0c641248e5b07660da413c80c09cb715f42bc83c303760ad413181e70e0e1c2c3d3873b0f021d643828e5b07c1386e0c98df88a4b1494027804b1a3a327429b8e8e8aeb318406e8ce28a4b15d46998e631c3634fc7498d1d0aee06ec1f68d3500f21b443bc870903ca0c0c2928d2a9c7f327429bc27d1bb514d629a8537003d15d60288e1b1a7e3a4c68e8e9519a638fc70d8d3f00a23a4c68e857519c6034406e8c9d18c2020c03c8e9983761b443bc870903c63a5e13180c09d2b0f0c1848e2b1cae393672687569d273a3c6ed8e6d84fa396664e80d119c5386e2be8e1b0aa23a1c7474e1b9cb234740278e1b1a660fb469a8e631cda34ac29280789cc700a47314e6d87da397270dce591a3a013c69c857d0af239b469a8e8d1a42386c67180d101ba32746308079000600a407c8d3119a6155423c81311d23166c0c981af0362382428e82b1113939b672c8d1d009e34e47148e8d1a4201e470dc6d11c361de417e8e6c9cb315f40e18e591a660fb469a81f307d20c846988cd3078200a402680790d9e1e9c3a2849307a234f422b85531b6d39660e18d390afa0f0c02881f103e60bf41908cd31cb201e40018e291a6a11e409986e50f361d5412983e11a4215c40698d3b051a327272cc051078615f436786d30d9a1e9c39d87a50f021d6437182531a42034c06f8c9d18c20a3469d859f0ae20f8423a8df90cba064c312812f000e149a129c2531cb234ec2b883de9d1f3484746c0e919c53a2e1f98e849d13399c69a4e878c32166a742c66f1a693a0e3d387810a4d3a062a8857d0b3618646908217040234ac68e831d1cff070c0f94e7d9cba34aa73dc7570bc21de43ce4e7988ce0bb432547058a5a18942cd85270c2e1c12734ce690afe39de2a8859a9ceb06ec0278df78aee37da739c2670bc139c618e81f29cdf0f0401483d09cd3184c30c8e691a7539b63848e569cd7184c2bd85ea9b97184c6e545258d9e1e9c3a2852507d234c41e0802907a2116c72f8cbf1a7e0c240a98cd29cd3099c6904e5f8782397a292c04f03761b3c36887a70ef21d1438481e50a4a15dc69f83e91a62397e01483d10926116c72f8d3d05da32fa733c66f1a7d399636c86f29cc70fa46984de39bc61d12730c0290925397e01483d10926115c69e85530cc939763448d349cb711d432e4e5984a609f469d84331939)) (q (ReplayFast.packedGroup 6 0x1ddc25a476b8ee212d239bc77309691cd63ba84b48e671dbc25a434d8e6e0d32398c73306991b6e39a834c8d7f1cc41a640f78db603da004c6bf00111ade35b80088d831b04004474f8af2017421583de8e97015c3a5474580ba395a397c1c11c2107362a581cc8e1701746f747058a0232220fac39d03e90f660b98d7881ff05dc07f4231838a08c20f8c1c303e107be0e181ee831305cc0c4418b82e6062a0c8c1730321076e0e081da83b307040ec41d5838207520ebc1c103ad07b60e181ec85970f141ec41c7838e0b2a0e9c1c103a506960ba81a485cf01b417346e580da377229bc0690a6d1b460378dbe8d77015c02e8c928cc704dc00f448980c6070c13e81f0863f00c418f428b84061222143c3a11b1d07ce03181c31bce161c143828b03e5173e03183ce8aeb1cec385431384321c1211fc207047d07ce0f9810b86260da203bc0770d0a042c6f4448983761222085cd3502c2042a244c2670bfe3782190cddf0b290b9e0e183211b9104d6720859482670c1471b410b80ee30d4001821d1a56042c0288b211a65042e61a80770006082468e8133021634840e1806f0b1a39b40f8413380ee30d400182091a3a070c10e8d2b021634842ba80771a6615ac1e1813308ea0f843a887a70e8a0b9c61a8077000634cc2b583c3026611d41f087550f361b941048d1d0216348472c8475038609f40f682fd091204d2173c077186a000c10482e71a3915d6669831b00da07b413e8574826704cc0858d2100ee30d400182091a3a01b40e1821d1a560c6c73681ec862b070c18e858b03dd04ce61a80770006082468e831519a601dc61a80030412347410e8d2b079e34fc09986731a69121e0e181f303e20c4c13b4133986a01dc001821d1a5604cc0af8cbe826701dc61a80030412347418a8c3501ea009403b8d330ad60f0c00182091a3a070c10e8d2b021634841e78d3f1c5611fc3a8875502621e9c3cd86bb0dca04cc17e81f303da161c13e8d3b193a10cc3f68db8879f070c3c8431f8782150c71c40038006364469a42df878634e20f2c27d1c15000e03b81e519c6000a0f2c003186a37a459082df00060f3c6698de9186a01dc36786d1063e1e9c3bc8d1d0e8a1c240dd856d03ca0bf40a98cbf004a1dac0a98cbf00ee16246e783e71a7a34c42a0845f07a30f041e843cf85be000c03b86cf0da61b443d3873b0ef21e043c78709063e34740dd856d1c62078c7108d3f05fa16246e786631a7a18942a085950e5e34ec2e78e3b0782318218fc6d30e761e3c6f480030216348403b81c300de16343bd81f107ce0c7413f8d311a7e34ec2a185690bf6165216fc003186a01e40148c6084f306ec0f2423f837615b416f400380ee0c7c00184871ca5000e03b8e5319a630d469980511bd201dc2b583c3063e11d41f087570ef21c243a887a70e8a0f3c68e81bb03c6098c03b856b078630d402883e10e9e1e9436687510f4e1d1403c8021000638bc098823f032602bc13c43cf986a34cc1e181c3063a162c0f982e7801601a464e823f05cd0c7e3b583cf1bd20c7c33043cf9a6637a41e78d1d19a637dc6f48c3500a201dc03c8029004a1e646984df780ee1b443bc87091c420bf4330472f80ee160c39743cf863a198211fc10b1a4230d403b80131c8e0f3c11f4de980ee1a1c6954d918d0a01da58fc1c3163d35f601280789a7311e41f04d37837638f2590c04f1642070c68e4ce38906394a630c3e71a612c86027804d1a3a334c58fc31b0ef51eb62a185670bfe16523ccccbf1ca218a42af8e788f23162c738476b9a7e19b403b472f9b9e3942382c6070b291b8e6f180788dbf03d409946658f4e1e422aac7a10f31149611d854908260a02288c019018d094e3d6872f0699042e7468c3480ef01dc0858065186a01ac72c410b80ee012469b8d3304a6042c030806300be334c68e8c9d0af2393a15ac0f508b600c4086410b9a6e042c03b42498a62166a0b2c6290cb9042e61a810b00ce3962085cd33062a34742bc8c3504a60f0c024800b19a601c40858d3508f20f843a787a50ed6338c0b28e671a6a144424f867b08ae34f42a982ed0cc9042e66983c31c52057c6718cbf01ea149403c820101ba3484630810b1a7e11fc71583091c59042e0af8cbf01ea15e40dd83c30216129c2be8dcf0cc634f4296859b07e618646988d3908be15343828d7d07a1042e2be8cbf0af206ec1e18b21163e0bf41a183410492383c15c82b502f618641318d3903ce1c1c38587a70e761e0436f875902160f8422b84751b22197469e85470e0914960af8cbf1c52334c2bc83c30d9e1b4c36886cd0f4e1cec3bc87a50e8a1d6438486e31c560f8469f84750afa149417e8dcf1a7a0fcc2aa8d308a4b03d42bc81bb03ce04bc13184898326030a18ac4891869094e1298d33186a39f469580490a4a01b40338d1d193a38a42bc82050786387c03c826304ca09b436986d11a4234ec39d87790c2e15ec3ac870907c20c5472b84751a7e0bf42f585390cc514967148d2b0092334c29284891a3936e605680088e9715c421983de8aeb396461a45558a9a117c1e84525840a01e46f48472891301a472c44738602395a03bcd3700ee30d41f88d3700ee30d4129815502c20fdc2448d3084a7094c695446f88de12e423943b380ba0eca291c5070a35122669a8077186a) (q (ReplayFast.packedGroup 6 0xcc2a787a105a21e8e3a686c3039d1e8622d83d084af095c0e94133826635746b680ef1a291dee2c08557050f39fc0f881d9050e075a3bac56303b10f562b181d6868f093c0eb43298072074a004c031078203d400482b483cb1bfc19981ce826734546b6813301b232d2099c1331aca0fdc0f28d7282670ca46b083d51aaa056c0b081551a2a33146b88cd70ef61d443ba87490dc20d1c63a81331ae60fc46b385790f491dd61948d6102b633140b08d7108b600c418f83d11ae6153c3ba8d468ef70ca46b0815519ae05846b8815b198a34546d98dd50ef60d1c63a43d58652358402f8537091209f46b9858d03da150c6b382fd0636335c02d83c102b605846628d7108f203e2194c32900be302c60483d51a8e00e43ba8d73040e3554244827d0a5207b40eb81d90586093412383690746030a3bac0390aae35b40eb824f0ee90f5610981f91ae614dc6aa432987aa0ca41fa8d6487ab0f546b983f7065235921eac6851ae10ca602f81e51ae614dc6aa83f107f2359c6b88d1507aa020c21c87430ef633140a88cd7092211e43d1832f06520c0444a477b8062116c1e683d10816153c712824f1a8d0f566b680e518e9079609987751ad904ce0f28d6d0ef6020c01a805f07aa351c2a287a11aca0f141fa83eb1ae2359c2b585950f1233fc21c87a51aaa335c0e1827d026607b23d0c3d51a8e017c0f28d6d0ef61e843f68d550aca12221eac05f006a07946b68083049e028c0eb852907aa12246b287a11aa90796041803503ca351c127864d0146027c4e1c11b070a13c46bb41e580be07f40f247ed806615142ca878b1b661bfc6808cf3081608cc71241e583ca35523d1c15b1ac11dee02f877a8f4315b43ba80830f421e443bdc6110ef635723d0c78b0f1236cc2f784391ace0fbc6b8831f198a056c0a88d61047e335a3bdc5fd1aea0a0c705477598ea039468a47738ada1e82213c56d0412078a210c4210976109a3b6c57900ba099c21487788eab00c467144398af201742f78e9703c50bee2df861c828f0a343ba4133803e051c05e412f8f461e12084c56b0f161e246d98cff015210ec1ef40ad815a018c21c81091b82326a084c439015a01dc0848c9f025e1dec0998c7d08f23204287851d138504ce0aa876c825f2c6c669410980c60fe41fa816102ae05746508c991902325c63e8c790ad61dcc02d80f500621ddc0998ca30ef6329c2fe83df0b161d443aa8cff1cfe375417d878905fa3254097833b035604223d2c05b05bd1db63448c968dbf0d0c1da46bb8b1607c221cc0ad0d76173c5908ceb08720fe43378ce4887310e40b08ce48d772c8466e86bb07f21a2467246bb99ba1a1c673455f9caa1d2a21ccce71a3a19cc2e78cea826315ec6e540ad815a324c03b8131193e0fe41f78ca10872326a24fc4f1191110e60ab815d02c231f463c8439192d04c60568c81192601dc287813119361aec3448c970af201f40aa815b18fa31e423c83e10ea61d543b282fb0eda1b7c24f82fd0612115c22d845d194e326465283f70abe373c65082cb0b06102c651877b0bfa1122098c3f100ca32843398dc5194d02b603b8d2100ee1e941fc8d2d00ee31843a7875505f61d442bc83c300aa06ec3d283f707e20fe464e815502b632f406c8cb9198e1fb407a80310d7a02b40984cbd99a2337c65e847901ea388a64ec07701b21a2466e4c618f4a0fc463080768f4b01dc64e8d2b0f4a34c2660c40d01511e9669080570e9e1d543ac82fb0aea34b40ae816119c233543d28cc11a5e03d4180812e99c303646704d31993a01dc69683ef18c134b606c8ce49a5732740ab81551a821a1c6964c9d80ee1a1464e4d2181b2336a68ecce70d163372683c6171a0d338e22d83cc847f016411f4ce199ba08fc6634cd38ee632023c1c0550f051e863cc86110f4132fe3068790993b03646734c958f221a2c64c83f5193d1e1601687848f1f15341e847079b4e0f2a21cc57900b6081c11f878f0e0e17bc6d9878907ea32640188791087202a2644c3811aed318606c8ce098970e7c0d2478f86021e3a3f6c7ed19c130d62be81649643036403b4b1d88d6132420f4b1b80c61dda3f6cce508f2331a3d4c409010d1e9e58d8b1d09a51e9666a819519cd1df63be8c81019e314a3d1cda70f211e866ef87908f3f1e442a180310f1636cc1e8479b8ad60f7a3ccc05504ca15b40f147918a8616523c7c70b0f0f39343a24785881e02a23bcc7790e151e0e3a7857904ca1de23c0c50703511df606c80e518951dee215842919451de63ac857503c51dde13f87758b0e07c2004c6e100111dce06c80ef192904c602d81308dab0ddc36a428b8ada0a2a189c53f062514962fc85248ebb1544743474180ba3a52239c3c31c550f9602e8472837306e41f2418182da06020ccc16f033106760b7819c8d2f1a3434b41cf8372073a0c1c16d030506160b6818482ff05b40bf43cb87820f2a1e6c3c10799067e0b7819e833705bc0cd41e78376079a1f0c3c307c1078e0dd81e28d371a3c34d43dd87860f7207bc74101ed1bee3a086fa8e6b1df439a473b8efa1d72360c73b0d811b4e39d86d28eaf1de43ab475b8f3e1d6a387c79f0e1d1b5e3cf86d68e4f1e8c39347338f521cca35fc7a90d7d1d963d087648d6f1e9435b45278f0e149a3b8c7850a4d1dbe3c18526896b) (ReplayFast.packedGroup 6 0xf147428b751d0239f4593817702f205d403580bd003e0a0c13e82af18062d341f48bf503fa17f43e84e859cfa39e4536836306a60a5c12f8e8189a205cc25f8179014a027c020841c9cfb39e453684d102ee12fc0bc803f1cfa39e45368e8115423a1406d8b749d0b00fc0b981791d093a0673c8a6d007e05cc0bc8e8116ea3a16127809e9d03017c0768a309cfb375c20e8dfa9cf339e40708a30818f09f40634e79819e39e45504e5b82ee05e472d4e2f997a0764174846c95eb140c0ce4a7d80d638ba530c53f04121652063c17902ea031a520c17902ea290453e8a6104fa031e03480c694c3290457a8a611cf2282a530ca7d0c32290457a84bf098e146c0b98175036e29840728e7913f529860b9817902ea29845ea8b41144a017c0ad80bd157a0abc0be852f102a07f403b4e7980be369257aca4914c2037457a4a4981c203ac5244e63944a282c07289fa94fb29047318a7c9ce32da45ee8ca71681397e5b4842916c929f61b1835b039a01a41488e5e948329045308af501962a5a520ca4114fa033c5244a4181b203945204c9980de3262735c3cf091d39a67348e6b019239b60678a249cd727ec06a8a609cd327fc52080e1152d399e5758afb04062ba2731c61514a5397e0ba80c29cbb11e46904a539cba073472f8a5301ba032c50a805f150d397e07480e301ae27ec02f8a409cbb07345758a49019a037c53e805f141508de019854f046e36b46804c0999a21514604452f807214ba72ccae504162bba72bc5a31cd5073672c81cd1b4a395c06d8a409caf395c72c4e5586c60d6c72a4e5b838200e400f4e5994c207340718af49caf039c0e64e55852238ba52dc0230052296a729c5810b3539461068217162d1c8e39181e29c9f009c0118a4a9c37010c70d4e4b8af6179a723c4630cf228e229cc5390b9138fe02e828a99a3083c6684e3d8b4637aa71dc1fd162538e62478dc2839b294c5758da5039938de2a1854516c2011c5894e35840a01e229ac17702f214d2485c26d121507360658a86818b0734380832b01892cf65498b3d051a031a719c17d15f538c63ca8dd11a0100ee718804700762832718ca1d00722c62717c17902ea031a297c17702f2075c0e0852f003d38b671681f7041a2842716cb0f04022832715ce2b041e080c5874e2b964a07dc5a44cd5981206e2407c58d00de33520dbc1b7101d38a617581d48b6b16d42dd853a9c370bc470d414d874614240a681a69c4710141fe857f1b85388626c81b51c2d387e1d1813f034905062848141034d385e1bb808b0305203e0da81b1101d0db61b6829b1c2d386e2b081da9b8b0e146e24e17844a091270ac4eb0a35384608e846a9bff13ac6c54df78bba09ca6c4c5dd1b121a6a6f7c2bd066602bc6b24d7f9afe09026f4c343069d379e2c581ee9bc3044422ac45501fd377e1c08d2a9b03140c1cc865b1b0137761be83450771375603481ec9b931c9c16b4dc5823606226e0c55d03ad1b2e13986cb0869192e2ac864b0b8936fe1be83b89b0304b434d8d81033d36e6129871104851be637c82729aab01b40f647218aba075236dc1df072205bc39886db0e561c7c6aa46f98df21c826d7c1df04dd36661a582d69b230af419982d69b1f0e7415883ba9b0b16b427086969aff1c9c38a4415880e10526bcc1e91bfd35d62de85b70a751b7e1cd86de9ae70d141a74d7185660d3a6b6c4c30845359e08082da9acb0e4427e812d0cae067c1878d618e561bd26aec069052535360fd8d4c9aab0c2c0ca826e9a8f09742ae81d88f6b046c17b451986fe0ab46a3450583be0c32252c505094a14623b1c069003d1d7e283877e8e730af40ef86db04e31c7c13847338d1e196c15e87388df7160c32e447d816e140434785dd086a1d7c3b186c70e661bec3d9819f08fa1a6a093c1271aed1cd639a87b48e731ce434d4d47873a0eea6a0c4eb191134fe15e82529a7b041c0c24d3b8b0207ba365c6cb0ec534e62b081d491031a744404d378ab2191c29c85c0867f0e6c19f8d7e9a6b010c0e94d338aae0752698c4eb1b5d34be0ea81d30a52002c0f84d2d89d6063a695c39b06860ee2665c08f015e0a740ce8ccb0dae1bda690c04f0af201e46cc83e0846f153c11b4d1d8aae324a672c06919c934560338d8499cf15e40f140fb81f6071a288c0670a22053a672c28d018103160628078884f15b4027842704f20af41c78ce384e61c7c36d4ce180d6382a249c6e309251e3e22f878e828f01a40a3464b8a72192a66fc0250f41337601f81d699af39543854ca38086328a66ac563008e0a1a669c0430ac20bc40ec4cd18a8a08da663c563008e0b2a662c02900f132f617581d88e6f150c39b41358ace17f421481349973153c3d04cb58a9e3404679840b0466381a3adc0470ef51cde1e88d0109b6112c20a875b0e6d329e2b98d369947155c650c2e903b1327e2a78d00993b0b0c1934c4584c61de2099cd6d026631140758d1499370934243852903b2075c16e824704ee0da418b81ec849b093417281d2993316340f8425785ca095a64ac6110b29324e01c81d6826b04d41ef4c7d9a02369c2ca476780be020c21c4237805608dc67942d180620b440e7430180b20c0413c446188c21d9c3b54c798ac2076263ac4b7091d318601c80630ef5302e2ab81d698131bfc3c585949643)))) (q (q (ReplayFast.packedGroup 6 0x2c5c5f68c11040a09445cb8e290cd6303205ec5511ca500ee30c85511ca6032c01d8a071422092451486190aa2131c1ad835f099a0c64247832d147a0c2423d8971026228d44ba85d112c900ee065803b02a629040218b4c8077032c50882490c3200ec0658551063228f42bb8a29098e13341f481311442122c51a805d08ee2894301842913921d644e285d30aea19540f34081808e2d3201dc0cb140609245148619097e13342358a1d08b6032c5148551098e133418c8a3d0b3604c42bf8a351442122c23b869913b50026391824901960c7c05e855d169a0944021803f1c52008402381d5059a002401d8a2d145219fc51c403b807602045618a6917f62ea422d854d19be1d243708e33021d02061048a4f15622d5459c8e6108b61d24370810f02fa2ba201dcbe704122d12004c723017a157412881d5059a0c7c7148249169a011c021846f001600fc0e482970196131c26682e7018e0f3c247803b01ea002454d8a7b15562a3c0408e6081eb2b7456d867315c5002600480c914c90026004847b17fe2edc566854319be02066dd82b4801305ac0b98175001206f40df87d90f7e1f143fc8377032e1a3c6dc400981022b340048a76810302043398ac2810300243398a688013012c0408009175219fc5d9403b898e13342478021007628a450189fb140e27fc51e83c1056a116c07a808100a611ec36e87f50d6d02f618f80cb0f8e02f451680cb0636031c4ff431b81960924514831b079e19cc51e431b80161f0473689fa817b032c3e38401017a002c03487c901921f0453440bd81961f1c20080bd0f9203545ea42e782ee131c266817500da0b9c18d8b1f0916053a200c249042a032c3e3831f0802171c00580411496032405e8a7e8b8f092410a80cb0f8e0c7c20083c5038605dc0bc801f00d21f2406487c1149514be233867f165910063e384c7099a1004037858d163e0f3c71c431f81960c7c2e3852f15dd171e50c87bb14590c7e0658249039215745a68251008600fc01081d5059a171c01d8a0313f628b4514831f08b61d24370810f02fa282a2e3c5c7043a1a145c645c797ce1a245c842498196134425f85c7149215745a68251007e011c20f82490f86031c54547c38f8628b4508820714312a2e5248b4d007e032c7344a498b8e032c5208a4914321eec3ae8a2c9493032c2e38a4114921d745774a498196171c520875d0a5d29065878a0d142207e450c45c78196171c57b85510c32166c2c08a4104aa398c5248a8a9483154409886190b3616041f9836302e60d6c0bc817504920adc67b8295013e002c6fc45c789a212fc2ae8b4d04a200fc02381d5083e171c1a28a4095ef1f1c0638af7144a282c06c89fe95ef1f2459a80d915ed1f060b981790f812cd603b821517a92c5e5a881fb16512a2e03b81fb1681092630c824919791f1e54587c714591f2654e821514fd1f0e3e187c8961f2c5c1088205161d2c5e59a81fb162d2bde572821515f52bbe5c88215162d14be10e852e95172a2c5a481fb16492a2e1048215161d1f265c8820916691f1e50881fd14191f0e10e820516911eee109821d141914be51682111649032e065852f1bc61f1c3dd87c303f201dc03d8da501b229fa3e1cb4100f6369406c8a828f771f1c3e187ba817b05e40ba827d01791f0e1ad83530f860ee23ddc063038605dc0bc87bb00fa007a065c7c302f205d40658d831515032e3e387c30a5e05cc0bc80cb14ae00d43e0c255013d14be3e387c30a5e017c3e08b5d01ae2a2a3e0c52f00c6017c3e387c101b2035c5b447c1950607fc54347bd8aba096c0eb452f839a00d429787c706b61f0c1a983b502ee05e43e0801f03862eb41fc87bc8f831f1c1ad87c306a60ed43ddc17302ea1eea3dec17702e6131c25f817902ea145c5ec87c1003e1ef43e4475d8b021d723e3caf70f8e2ba42c0875d0f8e2ba403187c315d607342978e588f8f1f0c57781ff03f21f1a57bc7c315de2bec10982190f8f2b946f18aea8f8701ec3e38bc503860f3c0b0817702e605e40ba807d0a6a007c73f834315ee1eee3de87c303661eea3dec1ab035e1ef25ecc17302ea06da5e2c36306b605d42c081f102621d745298df905251f1e5e283f100f62f141e3816117ea396c6018177098e12fc0bc851700fa007c3e0850f17b11f060b981750f8206ac3e34c0398062c8a5e2c07b1b4a01ec622855100fa14d474385350aa205cc0bc8bc50399311603d816102ee05e41fd8dd718892fd67338bf51bc62b92487c45f121d14be12d852e9bc700e45a64dc187f2122a65ec6190aa217125eccbd900ed31166228bd917ea036454e81fd1505311603b8a7f01b22b92601cbe703fa2d125facae903fa2bea5eccb4103fa2f525e2c59b1bf616fc04f4bad9c562dc471d8b3096eb160c2f54b4d84a23702391c72317b12c9e6f18d7c95ff158465e4aa18e86098c2f781e294db0d8c1a9817302f20284052803f04bd28c614a82b68e471c8c55080d915fd1f460bb8179038601bc00f47239cfa2c9c73c8a6d09a212fc0bc81751d0a2dd47408233178a01ac3e880bd175a1074131828304fa00cc2a78dfb18062d3401a8573146207ec027872319e52f1673e8b271b4a017c5188069169a07ec7428b7502ea2f1414180c2978b2f142bc805d02ea300c2148c4501851f4673c8a6d0082) (q (ReplayFast.packedGroup 6 0x5cc0bc80cb14a504a652980090e460d8c0b984c706b613340bc809f014208cc20585b900960c54024806300be0184094828f16ea1254056854505a60c6e5cf8ba316721e0c547431582e605e4050840b013e08cc18a854305a6369406843159b4a03d2173c05d05cd0b4e019831480972c4c5b0803300950926011872314a60ffc2ad8041083212b416541978f1e0b4c3d14015800600540118a2d14a61c8c1ff855b0082106472382ca802b1c8c52980350029008e00180090e460fe45108a250046184c51a8429017b22dc34e88b48047000c1fc8a15001202f40cb802283bb15e402e85ef1be6078a0cbc57b1cee1c8a05ec0bd0e4504a600481970e4605cc0bc809f04b604a20cbc4d1098e12fc2668b5117ba2f243c18dd28253034407a803b0dfa17bc6538e7101b62a0a07acba301b62a3a068c07701b629fa01dc0330a9e33ca011ca21144a28d43b68a10802b05cc0bc809f0b7e0282001c003002a008c0768bba8047008c6d280d10029008e00a806b01a1000e07a803b02ee05cc0018023004a065c52d8e4f148a0fcc6518a6514ae092409482f103b9092601d81970006008c0128a4514b60fcc5328e4f1946295c23381dd8d0629ca0cbc003004e00540cb80ed00ed065e39180f5021f05cc0bc80cb84b6027a001c00314a6005406580d102ea01a46fc40cb86c60d6c0ba829101860342001ca53002a1c8c01d85510012168c30985c10b86096c00187230af6184c2d185eb04c6032c14680d181da043a065c7230816014400480ed1682032c67386e9193d000e03980ed0005029e00b8df080970024391817302f2028404f840b0466096c589854f062900565b480f5032e2d9401d8009002a15f40ee8534802b294c01d804b07e62d84014836306b605d4053824901a22a1c03480150522030a00ac015002e1c8c2a880090b46184c29d86290b82170c5be840b0466096c2a68b13062b34046d68cf2814f2da40cb8b650012029c0eecb8101aa2a1c034806716621d0456a404b832e01cc1fe8a530e4603d40254197849201ac0cb40f581ea002c12440f5801600ec1b1835b01ea16040ee8315052607c2168c2d11c4e1c0218ac00b061307340ba8df883bb00ec07a85811b961c8a07ac0f50e4600ec098800b1caa034c54140f581ea1c8c01d800902620772173c5790ef107760ee800b1caa034c5498a970eda2a9a07ac00b039a00ec07a83ed007a0104173830901da2af2184c04f007e00840048d7d0d9e36cc076807719722f42173c0ed174503d6173803b0016073401f803d0082002439184bf099a0fb423580ed17462af45e8830908b604c407a8bdd17c61a6445e42d18a9e0b42184cba3157a01dc5c48b2117a10b9e0768b4082d7070401f801e807700ec5b880e915f5012e20c8dfa8077012c01d82e700d605aa173c04b16d2369408742b5809e0a2a124cda5032f2a1c068c0d115d505ae5b4810f81a62a5a084c2330149012e025800b01da029e06a8dcc8097012c52980a70e4605cc0bc80ed013e04246d68196814f37ec529404b8076294c391817302f200840148027004a012c2ad84190596029c1f3825b164614bc557404b818e2c6201dca5300e61c8c087803b009600840148027004a09240b98179014e096c58c8aaf0ab60b2c2328402809701cc004872302e605e402580ed0142027c15a823304b61d340b58002856b102c05480ca80971c8c004800b05ce0ad4205804b1b6602a407680ca85cf00fc00580090466012c37f81b901d22b92025c04b0d9e01e2025c17902ea0144027804b16790ad60b980a4807700ec5b24197881610640548b6082130024391823304b606e4589403b80a21c8c0b9817900760024391817302f20424050809f08161064119825b16c202a4589874d02d71b0c0dc41098ad627e4044800902d605cc020803f1c6e2d845898109014a08cc0dc86fd0e0233fc6e883df07c2340420384f908761cda084c04116c238dc2b58009081634045b48743021233fc3c8844107bd043e52980730e46043c5b28b7900a2065c0b981790142092620c83fe832f002471b813516d1043e06980ed17762f742b580090e4605cc2ff810f019637ec0528021008200fc1198b190a8a3352087c56b00a20224004816b02ea00a43d685430f161e246d98cff1a020f7c1f0840b086210bc6fd8737001637e44fb40cb88322e8a01dc0210052009c5b08b130832096c05340098e46002401d80cb021e065c5b882151625065e10d820d1649032e01d80cb14a6285451680c7041e283201dc03b021f294c063c03f0f7900ee06584c7099a00ec0638a15141a082c50c86e5140e04c451a80f5144a28f434c819707da288424a810e832f28f43378a28818f032c01d80c716263944372813101ea2ca45978699032e0fb43378b22832f2cbc03b8b2915a6134426384bf099a12543d3810f88fe10a44e440c7842208345ae8131018e03d61b1835b062a35741e740c797021b942c085510b36184c5bc8699018e0fb43378b6c818f2de45c08ad5098e13345b284951cbe11fc4e4403b9c5a2cc458981fb142900263918249001200ec3ae80f5018e043c0cb866f16b1065e0fd866f165d043e5a281fb1645031e07a80c70b9a1d741288b4d001618641b1835b1b4a28c207ac6190aa20c62063c1310eba00ec2a8824916a2) (ReplayFast.packedGroup 6 0x20f2281c38f072e25e20ccc6f10332140c4bc47238cae112c24d812d09011c0637482408dbb0ec447a869d11ed14be1cf8d9681830df462780c087131f0c1934305872a0e5c43e40c186fa1c04060416991ea022c41d40c1818603041d8852f02d21b741c481ed1bce321c18287bc8713312464181df0f9103061be8c4f018236fa0b4c90112560e4c39140c1876205a41be835707120e6c179811f1c1e14bc39186dd0f82077c0604723925224ac42687231cca2bd20b4c3b10ac20bc40eb800f001600e40b48dbe88d7132c25e846a8f93221c04588148dbb25dc36e897910ba1b9c1cb86f10a051f16376808b044a1c5c120416987360e7c0b48163094e053a3e0c7c1119103ce05980f28df31be46928d4d187d1be637c8209042a346a3dfc25b03211eee1c182dd0f911be661981fd187115de2c385e8876312cc3dd83b1073a1efa29ac37b01a10ec625987bf0f761be41cd839f0f8a0ec43e088bd054215dc6ea85348aef1be43e287bb07361f041d888ed0aee22f2476c69d12f11f161a787c50df1100625e840091ab194c4b747c18d3a232a3ddc7bb0f8122f634e892a8f93092c1b447bb8f921eea45ac2671a2d09d61cb82748ff31fd450d8219145d1fd650b8b5f043a2dca3ecc1df066e352a3e8c7930b651f2637c87c50f8f1a7424247c585660efa3e1c58b00d207c2182c305192109d62ee84ff04ea361c34d47c189661efe37c869d13311ef6034806d18f51be62598997068a1be23ddc38307751e9e4f786a313e51be6259899707061be4380c39b07711be63d3887b0df212cc4cb81f512ee23244948763015e0a8419b87008df31e9c4bb88c90966265c15683370df11e9e25987a7132d1ed60318e7e8f4f0e7c1c183b884eb177413a47a38d4e27ca368cde70da207b4036849084eb02cc13a47a18d5e24a23c7c50310f51d8e3b1897689671a9c3c7419d8876272a0ccc6f1015e0664259819c8f33399406841238202048c0c0817f09be022c47640c1818234ec641478f8d5e27ca37cc92910f61d8c05786f88ef316fc12f47639192077c494473d894611ba39dc159034d1cde0a183e30921109625c84c908491cbe0e482f88ad312dc6b6419982de1bc438d819904a5140e28185688cc723dc239883c827b04f433146c98d921c62391c8d508e6209236ec6dd11b518e60618c8486970e540ce431184de0d2c18840bb817618e2380cca91baa352a246c0af072a123237ccc871baa33ba1b6c08b08e60db4374c7170dd91b7623988288d8707446fe45158352020c28a45ad8c8a0bda092c7690b65045e08b8125003d134627684d089c30f4c210441589c216b420a46b788be1e7a31cc0b9003d17e6089801e824f049c4c643078e0a0e5437c419984de0c1c0cc45eb8db211ca2f1c2910b360a4a154c2a3055223522e3c03f181516e603483ce8b3701a473f457783be0a8467640c19902323410a81fd184e138c64140a781c2315a00ec0a70a7600740604569815e067229acc850a5f14bc48980b1109914be05780b310d514560d381a90a03019c06043af8e7a0eba165c0410595138e03181ec89a30f4c20e44cd816214040ce44c787a612b423744bf85ba0da220ac08f08761052218c5ad086112d6357893a891f12b4708448d89fa067204ec387013a0982242c9f30d5e26621a3c03f068d049e1c2812688ff04b427e819a88e7139470b446783b6075c01c8404888318e47414431811e0912217c73b0e3110061c28d7687ab178c2f2853a87170e54665404b8af2012a1afc56d14c103160278e34805700ac062435b8ad632521a6c3850f690cb601887a082e3010472240f782e203da191c033193d0c8602e8ce6863f1584714431b80621e3a18ac3791b09049e277812684af00fc12b430984061e620c3c03d030d0c0602d847285bf0e7c3c042d3886617e42b882690b3e178214dc381031902b62ae80ac84930f1c3e841db808e0f520cbc0470e5d05e61cf814082ef3664120416b8a0e1922094c4e90a29034627180d0821f101c26d84b4821304fc1d1832281eb0a4414980830ec50346046818281970e2c14d8225075e0d3417f826e815b00fc12d81da80c3157412c81d680b300cc2a783d080971e947268300804705dc0bc816a804316142f3401580ba04d2004c32103c5000e0018021144a285400480db13fd00260018021061201ac51080151452019c5038069142215e426384cd091a012450a8009144a1db416f8741146a1d6451e85750b061d1417e8dcf0cf628e2010c023039a05d46fc8023039a04a4391810f1bf61064025817902e6027c119840b001203d401080d0804704a400a8723098e1334032806300be01842468a531bf6043c20c80ad02f205cc04f82331bf6102c391810f0012012c18d80218a9e0b4a00ac02107de0052010c015078e000c004872302e6294c50a83ed07ce28945168a1d0c22150c01187d1004200f401f8a03141a065c51c855900b21e2c3d68595146a15a42d18deb0c5228f202ccdb30dfe02a401d840b0211008e1f38a1d07da28b450a8a250c2228442b687730f2227fc3c4806b0bde008c2c28a7d1b86098c24281e300b2281a011c06b1ca900560118009002a09241fa812901962dc45e08bd5062a369406d8a9c862b018c02f8b490f062a72094c00b006a0732065c1290e46))) (q (ReplayFast.packedGroup 6 0x2f9433a8b8a836706dc0d94a5b8d0e19b45ce4a3d947a2e3a52bc5610c89294e2c285f0949f1a4c34881c1078a158c29d45478a8e116420683ca9497098c2f840218d26292c59b8b850ada1eb43c88b990be60082525c3c70d26133c3488367098a12f40e08a4b0c5a14ec2c28a4f0cea2ee2527c7ad0cea304a525c55d0ac2292c2b6868116ad292e1898a498d02301a522c56b0ada2cfa520c68b0ce62e7251ec67517e528e6101805d001108e611c8cf284cb01541018265001128d61c0818894631a742d74a2d881a15241ef80011a0128a62ab825103a900262b68008944b0dfc15983ba9443141c1cf81a6943b00a42a483d08baf0bac2eb404b83f2012a50cc2fd0e89285612781da9423093c2e34a0d8af237b2292c413005a38c42924a0b899212ec23447bf89da11a20c0c37303011dce0348dda8e4705cc3dd84bd0f7d13be27e8722891f13bc24744e784061dca0cfc391033d0d8e1c08c4e82d7139c0b5435386c6000c2d2835304c1109e10484268e730e3c39c44bf806632d207ac1c501e905de1b8817688fb0e6423e40f9878203e2200c17305d2100425f4a0786ee060a1a5c0af0695280e009800b013d135e2c6853a8597106416544b38966135c61380ed19151efe1c182e90f7d27fe00c800f01451b0e1c1825f0d8609824fcc4ad08051fe637c84bf16e6285c1048b328feb1fe43fa498d86fa37d23fcc7f9042e086c5c94117822e35da418c55d0b911aee6ea86bb1939029e053898d19e203940778c1c814f27e405345398a5a14e22fcc55d1925135e25980d301b630b226ac4d709b21354418455b807a17e2165c55b059512ce64284b319f112fe17284be93f7159c2ca49f993f2316406f8c2c93f3039c0768c18814f33e40538c2a858b0b1408980fe8a0b0e3c282462985ee18a42d6c1870b59067e27e812d033d27de0ed87210c9a10824edc2bd0f8d272e0d788549367193469a818891ab158432347ab91aa1eac4a748d58c7a2352168c02905a1266604b8119031126366788c1f01c630f24c2c2bd19c525d601a8dfc92cb05540d34907838e0da2415cd230d0a34920cdc391033510d627f80b308690c561c9865b062a380c28244df86e6137c69e481182da05bc40844d389e2046426941b3905606cc0d78810905720ac0d5886091db21340d58824820b089408242a9823637146ee83570551237e6bd894091ab18ec4a348bd821209f470f44d38132062a229c45309a518b62c4862c902b1f1c37947dd87220e644bc47c7844a0dc435f47bd8702381204ec5bf013910d62ee84348f331e6426647b78aba17023d5c64113b91ea61c78d3e866b1ea419a893a8f530ce419989588f4f0af416b47a18caa23523c7c019001e028218ac4fb06291dd62e98d80810b02141304435880e10ec21a42d9820e0b6239fc3bf0f4d1cce6e487308d8318dc31f85268aff15fc29d4335866a24ca350c7270e6118be31786a0820b0e3c2e984fb0e65040e08181050d811cbe34e89508713387c09f838902111b5e2ae86d68e0300fc36ec55703b11b5e01c81d88d970dcc26f8107030111fe1c8847e861f011c3ba419b825a13f41878d6103351a8600781c68d2f0ac46fa46638aa6191a16ccda905b1176e130825f0baf00fc63c45c38a3e23544bc451f8caa195c4f344b381aa30aa0cecd53033a26ca242c0130016028a078c39915e9030624287a7090a03044f980f1090b0efc06087c686db0e1424242f386da00e4179448582360aa46e240c186fa363c06043b1873a37721d3c22f01261ea21b7c3d31b8d052e0a58d78838b07140e1829086173584185436d85e6061c0eb434d8aba170a18ac65b0d350c16149828f0b0e39fa122c2451c150bd631a86b8818303041a282bb89661eda154c18719ba0bca0c3c2f30ac20bda060c0c1090a030415486a1030d0aa6060851e84e70e5c05985dd09fe10ec20386ca84df1eac34b41878f46265a091c4ff1b1103060608123030d06fe0448db0830f0d341ab8ddc824703041d8812282ff1a7443e4169844a0c52091c385023637146ee835705e6158466e40c18f7a03041d8818702d2048c15487a113e60ec447a822502fe1c6c3e489cc830f1a3409187a1071a0ec4154836f02da03040df808b044a11cc1b6817f04a61bb4350869505761c5c67d8c5d04e609040e482f9030e323c05989ce837f048c1d381be82ff0ddc373871102fe09bc120427386ee0bd417b81c9020209ca160c225048109ce380817e84df040439741238762048c40a4199873e3772091c37d0196313c06083b1060a1b741bb829d044a048c15d82c3033208941bb816d0d1e094c35f86e70de611cc3c7412381160ddc1d882f505ee07243808122833327cc331887d03321b9a065c8bd1251030606080cb10561a9c41e42458016383a0dfc3b111bd032e06083b111be23b4483848501160ddc0b682cd019611cc078c6a7132d032e1cb868f044a0a7437386ed0db21bbc38d82530dae1c5c39f827304de06fc07882450482176c2eb804f03f6152c01381cf0dfa17bc13c82c101961f7435c4907818223b40598985139e1a844e648ed8f42241a46fc8df11ea1a8447b4815932e237c23986e70e36121446f8907053a08944c287c9872e02cc6fb47c3881a0c8a18ac379062a1eac21847c1873e36fa3dec83b0d3a) (q (ReplayFast.packedGroup 6 0xc457483c30d261a440e083fd06262f5c20688ad0f9a1f2c4578d011156169c29d87430bee15942f78bf90d7237ac2c18b4b180219643a2431387fa0bdc5748313081a181445543138ad60bdc2a4818700622ba41e186930d2207041898347069a298c2fa841311262f7c45687cd0f9622bc3a185a70a761ae42c1864f17c90c4e2b582f7030e1a445b5860706250ff62f982f70b4a061c0188ae90c460d1c1a68a6117ad0d362a4856b0b2a1e2c6d98cc11126298a17bc18715d21a4c34881c105ee2f6c2ae85c10be60c0c5eb856b06271e7c22b845f0c8a2f82181c6930d22165c29d87d50d3a1f5a17bc2f715d60bdc1ed83030b220fea181c18702020bdc2358ae907b60c4c55b845f0f9e0ff41fd843714090bde0c38ae905ee0c0c1a68313156e117c3e7843717ee29bc502803f111d10de34986910382031c2ae8a6b0a76165c2e04313881e229422f8c07062604c45fe434d95d20bdc18181870ad610dc207812f114a18442fe845f16fe303c1a68c06886f061c57482f7060615ac55b845f114a11143cf43038d22295a17bc18702022ba425e84cb08e20bdc2508303087a197425488bf086e22c232ec6530952232c21b88b6887b22bc32988a6860715843498303018e1724128843d14f2039c5c1443d8d2230d4555865d16e62d2c2c1876d17f10c0e5fb8c3502650bde22b856b0c1a1e7a0c3cae9097a132c0c38cd305ee115c234867d0e0e00b420787cd115e0f3425084a90e8636cc45388a90bde1e2c3298303165a28642b5812f087a228a596c6930d2207042ab853b0afa165c2e081328607334c44d8a1919460c0a50ccc011556198450c8b4a8e0f19f40c38cd3099612f417b846915d21c1c530c40d0bb1226e2b586050f211c1e669889b14c2115c3838af705d2157469a8a6f17ee093c5bb835b0f161e246d98cff07a20f2c000843b0f351c1e6698ab711362cb40638706965b2e543408bf6956f301c0638a7494c3150c2a68bfc9137334c0218ca306060fe44474303881a22b434a83028cfb061c6698be10cfa2adc5eb467d830e334c5f084cb097a0bdc2348ae90cfa2f6c44d8b6b165a298c0ae8a60965b104c565c6951159226e22b867d17b615ac6698be10a9a181c2ca878b1b6639bc0ae8a2685ef061c1ed82f711360ffc6698be1156f328c1924a6187b60d1c2ab83fe91370bdc44d81869493093c0e9811b0149291e456863b1149226e0ad8cd317c22e2c0ae868317a5224e0168a608cfb334c5f0855d15ee0c9633e8b8a85ef061c669804315d21a4c1aa835d05ee103420783250aae328c4498a05018e2d342e08a5914aa184c53883b708520eac44d4a058aae1a4c34881c1180e29bc1a38b77140a14ec2c0857b169e1db46024a058f9e0fe422c8bea9127010c447c557111e031c1a38a3301da2dda447c9fd14de2d340768a54864b103c2068cd3064a1c1c66980c7172a29245fb470794b229d43408a6a864b0f6c0ad83fe8627303c21488a286072e6c3e686930d220d741b081c10aae14ec2c0857d064a2d5c60b830311250bde57485d8830f2ba455f870705ee061c45288ad11aa342a17bcabf0e0e2ba425e84cb08ae11c423585610626235456282f7156d1c1e206840f158e031c5234313915e12844538c350ca62b3a17bc6930ad60bdc523812f0be618142e08ac685ef150c0638347158e2ad420687070625061e5748abf030e1a443228abf06aa0d8417b81d9007200fc50280e1148d061e1aa84bd06c2132c2ae8561030e2b1c5658471081a22944568643111d2c8e33f8b22965328cc10d8b76964b2b2c0ad8b238d162e6a32fc47716b51766457869d11590bd61008b7283cf2eac2a6831d169601742bc81bb078612f4265810108be0c6c23887430bde33fc5918a0d0e16160c23a8bf90cc20bf40f385dd0bb20bd44f1431d8d22162c18e865e96471a4432e865f08ea0c745068b4a963319e45f84aeb8ac22baa58bc8a1113a1a7c44f4b0f8cea2eaa57dc69517f915de349827f0aed2bde0218ca0958719a45758bf08ce319b446a86708cdb19b45614af585ea1d0a577c2051ce92bae3488cd308d61912574c4cf097a107c063841c95cb19a451f4ae384d2245256ec36506aa074c0ec855d04c12b6e133888c95ab05f457e4a7f8afe29fa211c4cf097a020450a84228ce319c45c94ad38cf2305a549c691174e19d45498bb88ceb19d43348b8511aa2ed22d9c59f0bea16ca566c669147515fe0e085570afd2b0e3338bfc8e071a442c487028d6f2e4c5c28b9b156e181435b4abd8052330226bc6930d220f1c26b4665970a2eac3408bb48883199422085ae956318442fe8b7a955f0bc40564aab8d22162c32e4a9d953a2d1c46a8b57154e19a45ad4aa78d222a4a54ec3c70d26133c1b384c5097a07043398b5b0c5a158433f8b569537235451d4a978cf228ea549c58909061972547cbb50cfe2e9a545c67917692a1e5e68669179d294e3498a5291ab1a4446a4a839706189c5bf48d585d6235253fcb7301da2f5a53ec0df16e50d3630a834c94f71a4432e865f08ea0bf43c3c787141915fe3498691078e15fa53bc03f049e381a539c693099e0d9c26284bd17722e841e3862c94d31a443224a658d022f82482c5630d222412530c4131a0124162318644869b1a4c128834c91ff23fc3298904836f) (ReplayFast.packedGroup 6 0xe40f3828305ee17a429484ad02ba16b40ec41e780ba2ba4306801d051e36744d183470856079c521428f80ba007420080bf8d260d941ae85e70bda161c147405d803a2ba42f9805d017e031c2228a6b0602290c200c18707b6051c2008b330436086450982f7166d10060c383db0412080c1038a1705ee2d7a05fc05d0be600740c38ae907b61a4c31182f5017e0c042008a7714a2082410389fd05ee2962200c36506ba2a145218207049e2a34326840101490c062158303134e1d4c3b286a5089102fe5fb8a6b007e093c1a38e070ac22a7c5fe842b0d2a269202ec01d0092061c1ed8693019e02fc31182f503ce2fdc54f8b4b0a92224c141805d0e8633fc2f8858318020c043018adf17d2122417b83fe89132d2c5c9820502ae28ba0f3c693003a0bd402487850e8633fc0f342f584fe161c2f841e78d22169c506847503ce1bec52d41e7830e169c10483db11aa0bdc54b40bf95d211142ae801d030e02fc2d381e704120bd20f3c5a7030e122410181e7145d169e5a586790d0e2d5c46a8b3683cf061c10181ff17260ef457b8bfd0cda2b140f38c0089132dcc5998a17040e19e45af83bd16fd0c4e54f8a8904062a1205fc691033a38f200ecae9017e007460280c7088a29c40738b7a833b1fac34e87e8803b02fc00e8a37033a0c4c0768b7a8627155c1a380e114e106761ed83fe803b012420685a5033a02fc57484cf098a12f4265801d0c3a0c4c6e980d916010c4e5fc8039030e0f6c1ae82f70626017c5cc8529040e075c0ec83fb16a60abc0ab86ba803b00e42f9869306ca1a441aa81c10aae347436e83fd08562aa418e8261055e165c00e431d807212f418ccd8b1bf9067605f83db0092061c57486930d22131426581c1079a3014206819d17f2155c18c8b7b0c161f9c4dd853b0afa16046098b530402194c51b8dc1135d0c662ab83cd180a15241a38a7111261d0c67f831901c228da18cc557068e29c426784c5097a132c18c80cf1ba50c662ab853716a601741fc8bef0c060c64609419d809202fc57483cd180a10341ed85910c0a268c1fd843f095e0672189c591030e0f6c17b84891732081c5a940bf80922ba421480bf063a0c4c1e68bf70bfa268c574804907b602fc214831d06260f345fb83ff07f6061c25e840f14de00fc2d385a9849e074c6c580a48b4f2ddc10c816117290f3634987b6863b2ba402480bf063a1114310431d95d2012430d80bf88521a4c34881c10aae169c2ab84290d261a442c085970b820c4c5a7870b0ea202fc6d9834714de00b420783cd1a02115c2a68645180d02fe1b2835d052202fa189c40d0bee268a05fcb4f16ee1804133891480932ba4349869103822e941898bab0aae01245d785c10c262ec421484a1069901261898bab174a1a4c02485f30bee392c5d84049974a17245d884290b922ec42b8831d06262eac2ab8ba515d21a4c34881c107fa16a4208879d14ba1d5c041870b07be2cec024805b0b02166c56b813f017d172618e85a506262eac2ab8ba515d21a4c1b2869106aa07042bd853b0022075c2e48a5d04c2104430b87e68b930c4c5d5855703821a44349857b0a7600440ec81d715d20d9425e83471b161b0a2d4c3131756155c5d28ae90d261a440e083fd082229741a38b630b5215942bd858117622cec2cf8e728b531a4c34885a78a7612863f8869d0fe50ff64d187e3069b165c29d431d86262eac2ab8ba51522036c0678b63068e2972189cba5030e0d34548831316c619d45dc80cf14ba0d1c2b08bb50d022e141fe831d143e082459d44458d26157412885c887fb0ef454543138432086c1018b85143e2cec0318312869b061c1a68b630432086c1018b85143e2cec02f8312869b061c262834d170a08741038a1f167609f4271877f01850d362c8818707b60bdc50f8209167601a4189c3cf06990bde0b083fa830f061c5d282f716c603bc578430380ae10ac3cd42f7830e0bdc52e83131572010c5748a4885ef061c1898ab919a62ed40218ba515d20bdc5b18b4d175e104456542f781120bdc0c383131572334c021829715ba0ba433242f7830e2ba434981c10aae0bdc5d783030b810c4e0c38355097a04041898baf018e29740c884450d3a0ff440b444590320ff60be8af08627061c17b8bab0ad62e941ed83ff062614a42b083fd1772111453d8b3a888b2ed45d581010b9e1a0435b43fd830e0bdc587431385ee061c5d58313069b19d45dc4313830e0bdc5d5853f174a1a4c34881c1062614ec2c58583167600545d8431385ee061c5d58ba50c0a169457487cd0fa6104452e83470c450bde0c38ae90d261a440e0855706060bdc5dc857d0a761f543e685a90fa50bde0e081870aae0c0c5d28ae90bb2104452e834716c6182c4678e530caa194c3c38b3a830f2ba41e186930d2207040c3803105ee15241898557069a103445687cd0f9622bc680853b0e8615942bd857d0b2e22ac2fb85a71826193c35c434d8626155c17b8549030e00c40808ae903820d34534845708d60f443a686d307fa10f61fc8a2687fb014403c434d82021a4c34884bd099611c45f0845f148e22ec3e785a90a76165c45c431385ee061c018810115d212f426583130ac211c41a6856b07fa2f8422f88bb114a16a43cf43fd9982369c44d434d97ae2ff4206845f11490c4e17b8549030e))))) (q (q (q (ReplayFast.packedGroup 6 0x31c2228a6b01ce2dca092c3c7003a2ba43498691097a132c0e08125047606545d58bf9081a161429d856117fa0fbc5f4846908b22fa426284bd15fa145c28789a8832b06545d883ef03821a4434983c70b0a14ec2b08a8e832b01940e0826909ae15841f781950eee0c046074195838209a426b8561003a103413e8b7f181e051c0e084d70ac22ab45f8801d15d213141ae84bd0a2e2c0c0d4850f1152219c10c819517362c7c570427d838209a426b8561099612f4234801d081a2ba4032827d08be1164560815b15f22dbc1aa835d051e2e3c14ac3b50752226213ec58d114a370c13e867f051f2dbc10c8b8e84fb13142658b1f1cd509a600e840d0c0a16941e38ae90d261a440e0826904fa161429d8561051e2d5c1f7867f168d0a3e147820316fe19fc1f78b6e851f15b42c286050a7e1a4c2ca878b1b6633040008a4b001109f65a98b7b0c3a080c455426984d200745748b0101b203945548a7714e109a60e086910d260f1c2c2853b0ac20fbc3428b18847704941e386930d2207045178a370b0a14ec2b08a3b0cd219fc51f8aa71455049600e859f0bee04945178a1f0a7e159c206823b142e09a44fe812f0f0a1d0c3a387930b5e033c500828f142609f464c428f943e0f040dd82070d72286c31a8a9a84d3007450f840d0b9a2ba41b2835d068e29dc2948561140228ec216867f145609a46e1806f14260a54485426989062b9211dc01d024a287c2068a2f0bee17342d28ae906ca0d7414b828f0c3a2434455826905221fd403583cf11aa2b3451f4125803a17dc2e685a5078e2ba41aa84bd038200e403281250a7e0eac14b861d0476103429283ef04d20edc1928a670ac219fc53a426991560a5c2e6836506ba0a4c64c890d04d20c4a11dc2970a7e01942fb85cd078e0d941aa835d097a08ec1db8293152232641328b3a876f020c6fe801f022235da11dc2970b4a0d941aa826114ba104411d88e8875704941d5856107de2a3c2e685a50c360eac2b084cb097a0fbc234801d081a2ba409285f7137226ac1db863b17e10ede57484cb097a0fbc23489ab08b2116c59243ab824a00e400e85f70b9a1694574835d0382135c0eb8325049e2d8c30e8da3081a26ec48685dd13450c9600b81c100ba00e40eb8233098a0f1c0e084bd0d26133c1b3862d0a7e007420685b30f2a37443c28a790ce60fbc5614125807200742fb859f0b4a2eac2a4840d064a2dcc1d581d7068e08cc0928a6a875715841f78bfd003a2eac20685490782167c57484bd09962fa423484590a8e1f943a183ab0d7215cc2b78683169630042e78b928757116431a89ac864b2eac2e68ae9097a132c14b861d07de2fa4192856117fa11a422c89aa864b2ba414b85cd06ba070426b84671696368c133890c863315942bd857d0b022f2c5e78b3f0b3e189c0dd86b8860319fc5f742f78412013c00442f591aa1644336428f84c6099c64c8a1283cf173c1de8a86836f392c5e54187980e19a4553813280bb19d4539401d802e2ef42bf8bd7003a005c5de857f17ae0f1c34984cf06ce131425e81c10ac218b446a81b680931a4c418401d97c219a433f8be5154e2f4a00bcae9030e012400e801717ae017433c8be0824b0494449405d8a861a4c2b081e716d611141a38bdb14c6104c44987470f260a3c11985b317be0bd45a18209040e0172147c56103ae0c7c01c8b8b043a289a0f3c21b0432017651383bd1715005e00e818715d2155c00b844516d601746698a6908d623545c582170879017600e8ae9002e11145b580c714c6033454c8be100ba0c942dc866717c9017600e8be115d2155c00b81e717be11145b585a50092061c1b2835d097a132c5a1829104ce07fc5c58ca3157e11c422f89210fb61a6459640178aae0074024818715d21a4c1b2869106ba12f426581c117b601745ef85710b3e005c29d857d0b022f945a1828f14c6171c380824f16d60a44133820103fe289c5c5831d077a328c54c8be1157e11c4219890e851f06ec2a483c311261d0c67f86b90ca2283200bc01d17b601745ef859f009215242ab8ae90022302c1198017068e298c20988930fd61f8c3a385d10fa1005e0088c0b003a2f6c02e8bdf0b3e15c40248549030e2ba41e1836506aa12f42658261002e2e2c65185d7157e11c45f0845f06361fdc3dc8af4802f2dac2ab801103b2005c1b2835d042e07fc5138b43063a0a4c6ed405d803a2f6c2ab869306ca1a441aa835d038215ec29d80111816017430b8b6b04c20a3c5c583b707561f7c34e87e0851f007402484bd0996328c2eb8abf08e22f8422f86950fed01763498e4a803b012457486930d22070400e805d0aae15ec29d8011181607640f385e706ca0d5430b8261051e10340ce428f802212f418c8aa3085612820f3c6930c26170202ec04900ba103420781e717ee031c53541e783ce0074024805d081e100414780c714aa036c521428f83ce012402e840d030e2ddc594821904062e545a785cf077a04cc3348c0683cf012402e840d081e2ba42228bf714de0d1c2b08679180d017600e8049030e2ba41ed805d079a079c5fb828f017e2dcc0a3860b169626e40ff83ff17260ef457d428f879a2fdc1478283850617b2147c5771696152454f8d9d0e9e0d1c3a88a6b1b66224a0f3c05d003a0f6c349869106aa0d8414783fb07fe) (q (ReplayFast.packedGroup 6 0x1a446f5858b0c3a28dc51f842911661fd42eb8acc817f285c517869306ca1a441ae8a0104ca284c2c68deb1446187451b8293024a2b8a010c0110042076c2d2836506aa00741308187032a188c05f40218022076c2d2836506aa0074130818706ba008430e819d032a0a4c092891511660a8454480d915d90656008830f008e0f141b084cb038206520cec1b7033a2f2a0dbc3eb0021067600e81870b4a1874010801103b60d941aa82610ac612f426583eb07ea2f0c5b38bbf033a22cc10c8b87077a2bdc5e68abb08da06a622e89c0833b00441f5830f008e0f141b084cb038210b454a819580be020c6fc8dd7027a156c07f41878022007400b8a4f0aca16442bf857b0b0206541fb805c824b10ac2148aa880bb288c50b8a371426167c21482671cf61c2a00ec0170022293c2b186930d22070450a8423003a0fdc2bf857b144627f451b84110bee10a41fe401d8022108c66384c5097a192402e8609003901760088423198e12b400885a5149e01742c1861a80bb00442118cc700ba296c3388c00802f16940088a4f00e6005c09285970806161430d4125802e01cc0088a4f024a061c53f819508061314265857b0afa1604245819d01da2dbc5b38b83085211dc4e2419d898a132c2458b7b1796304c5f78b53040211dc46041958c1617dc5b9857b16f5061e00b80730022293c2118cc700ba061c2fb81950806161401041958af615f46098bef0cee2e620c3c017098a12f428b801c824b005c26284bd0a2e181400e405d8022158c02384bd099638ba024caf708d9005e0088a4f07e6005c2c3804900ba28542118cc70952118c3048125030e08242d341878c1229ac5fe84110d2a26e2092c8cf119a1a7c463405d8092004452780170b0e0f9c1f98565061e049402e86050a7e061c2ca88c70f1233fc076843f16ce1c2c599405d80220fcc02e418780e60d941b3835d0fea086c3fc4125898a12f428d404980220fcc2d280490846188a024c011095a331a00bc01107e6169400b8423198e12a4010861b0039008630285f717f1007600e89f50d4a27ba00ec6ad077d005e076801107e6169430e81db06ca0d5413083e700e6293c2b2830f06ce0d745b38b7b16e60f0c02884290b3e17dc29f813507be1fbc3fa87f90ea2175c2c58a831d0500460928073002215fc00b858d00de370c2538404802f005c008857f024a0074024805d0c0a14fc0108b631676013c17b828b04c6294c5d84021803a005c09280110afe012402e8605157a36cc3c5835f1666086c54e802080bb03b45b94049809200442bf8125003a2ba406a80e1153e29dc5354049809200442bf812500e6101424b8a928093049400b801d0c0a2af46d9878b06be00442bf85a6802f049400e8ae9030e005c5d7840f14de03b45bb8a7701aa2a8a00bc187002215fc1e38125003a2ba434881c1018e157422283cd009235d426b8585002e103c5358a7114aa29442a182b4802f0704008855d0afe005c02e8baa830f0044574836506ba07040c38baf0476157422285cd09ae2d8c0ca82911676099c4444187802215fc1e3812515d2061c5fb844514fa10da0c3c125005201cc008857f080a2ba42a180a90e8636cc2f7878b033a22bc0c383cd04fa17cc4fd4187833a00440928187169e15b4027827905fa19543818132830f00440e084d70ac2061a0cec011024a2ba40ca821d088a2e5446a8186832b0654008857f024a07045b98b770412157426b8b32832b00442bf83c7024a2ba434881c1043608045fb8b4b079a01242c68d748023049403983ff024a005c5d08029003a2ba40e08557036e2f1c2a4840d1a021d1c3c98011046606540ce8bca832b17dc1404011802e2e8400e81b7178e103409280290a9234043a185ef0aae0f043498691038234cc60580110a7615f42c08319179e2cfc5e68aef05d62e1a092c01d15d2005c34983650d220d540e081250aae15fc5d08a230072347436e8195035206dc5e38261081a06745e583fd063a09a20cec6930d2215ec0ce853a836f005c2bf8ba10aae007457486930d22070406383cd14be103c0ce834c8353005c092857f032a2d9c00e8ae90be6182c1e68bc6832b049400b857f144634741198ba10aae00745748693038211141a38bc714be152420688930e8e1e4c0ca85f30bee06da0cac6930d220a045e5857b0c2e1f9c29d4125803a005c0928a23032a297c0728af2832b065401c8ae9097a16a20cac01d002e2e845e181a9178e103401c8ae906aa12f40e08b67032a297c0f38b3f0406139c3e68a9500be0eda134c42d1529079e00b801d17422f0c0d48bc716ce1034574835506ba079c5c38219052a2bca0f3c01703cd065630285430a4a03340ca8bcb028e2a520d4c0171742007457480c7088a0f3452f8b670be61e146d9878b019a2a540ca814717961eb410c81e7170d065659f8a4504d1049600e8ae9038204940ca81a91466287c063855d088a0f3413e89fd09ae285c2f9856704d2284a13ec3c7003a2ba434986910382031c2ae8445079a135c29d85f30aca16145388b7b16a609a6101812e84770f1c349869103822ebc5d8855d0b0a14ea0d4c3ef078e2ba434881c115d606a433f8673180e305c1e680490b1235d20d4c3c70d26133c1b384c5097a07045f58bf10aba19a43168bf2832b049400e8ae917ee) (ReplayFast.packedGroup 6 0x30221d5c43f075509660088258860f004418343cd8a7e16ca1c5c4f707150f1e008875a869b013c1a643c58aa638321e1c01118c10efe0088b1486230e3c188410586e2041208bc385022d0ede00887ba876b0de42184123872e048a1c5c1b107150ece0088c9a813b08ac04e40f3887e03ca1d5c29d01660a1a05bc5dd016e36021d4c4f703620d2a1b3c69d100506560ca86f88527136c0ff41c58526071405d40a18026002c0504365874a1e021b0c36112f507fe0b781fe86c31a744be435d870213ac6968d7714420cfc16f4259849609641b4435580fa01ec00f434d8402329a19fc083007a061a00ec54f08b60072192cd0d1922035461841978842065c03b427f8b0e09fc08581ee830f061c68a4117830e045a09ec187027902ee0c380ba81eb061c07a431d830e35d218cc18707a904560c38114862f061c2da4279830e14ea00fc187003d07962b6804f0422009c18b827900f215140f286ce862f013c10880271c390c4e12a8e06860f010c3bd4301964e337a17dc05b026909b601e84be80ab09b402a8008839b15ac0924023830e008c0e642f5874604fc1a08c9c85a3084416842b5873a0ab46d1429f873e289214ac39b14490a461c086de851f15242924195841a07dc1078c3a830f061c0ca828b895e1472143c4d9036a1b5213ec4ed08e109a6008828684cf089405b830684931a8416a423b857a0ccc32b819a84730cdc0ef8d50846f06d428941ff880e10ec23e41e7855a36aa0dbc345131906a62a5823882830e940a0419d896e35da0cac8010d3a201a0c3c6ad0d4a2032085c317021504962a28594817f0e046c740bd881e08da040c5491125017602e8ccd08f6342202ec47908ee333a024ccd70f8500862a2820f06b5007601983d0802f011c0088249101d004600e801717a60044527830f00922e2c1758be10cfe19ac01040498cee1a2c010cbe50afa2f5a00ec021002e2f5c00e8017171629944828010803b00440248a4f003a162c18782eb15a60bd4024c011149e00742c0801717ad007600b8011003a0fcc5eb401d803a005c0088be5061e0bac3348be080430fcc008401d80220c3c175801d149e15f42c4801108460fd44fc8cc6803b004452785830afa162400b8b6b177a2f845a18bd717be150471f4017802200741fa8021002e00445278049017e162c02e81250102061a02ec01100ba02f41e98011149e02fc2c185890042164400b8195010218841e64195978e10a46024187830e2ccc1038b5e824b2d3c1038b94817f00840248a41004228f4024c05d003a00442b184bd09960ef4024405d8042164400e801103b6293c2b183c50d261a4426284cb07d6331c1fa842300ba37ac2c58ab105f6122c05f88b9116623040ca842909362efa05fc4c50022158c00e83eb07ea132c527805d0b16122c0ed80210b22331c2118693078a1a446f582fb1562049405f89d7033a2dec5f7821917320ef457b8c0f08ba2b220cec011003a0fac1fa8a4f00ba162c010812508522efc3398bce817f02fc10c819508522e1c5df8bcf08f6055456c41959796304c23b8bee824b00840088563003a0fac1fa8cc70846293c02e858b0d260f143488deb098a132c2458ab103b6164417d89c5017e274c4e0830f024a07ac4b3865b09362fca092c4e3122a0a7c19f8986817f2d9c5c1847716dd01760088cc70846158c00e83f507d600842c88a4f03b60d941ae805d15620a442c782fb024a02fc5b38b3316f62dbc103842916be27041de8af716fe117455a4125919e22cc44685dd17de36dc33f8c0e817f00440ed80210b22331c211805d05f62ac42b1801d07d60fd41018187167e2d1c5a983bd15ee10a45ab81a9156501760088cc7084600741fa83eb0042005c52781db098a132c2c1848b00ba2fac5b78b4717e616fc30882031182194c467405d898a00442b1801d07d60fd42658a4f0b06122c66384230042005c0ed805d024a02fc6698af71645017626280110ac600741f583f50996293c2c1848b198e108c010801703b61a44322805c824b13140088563003a0fac1fa84cb0916331c2118021002e076c348845d0c8a04920c3c20304322cda05fcabb156a2b1c56780bf156504965e68c0716fe305c5ab80bf8b7e184423b82031181017633f8c0716fe16fc30888b913ae080c32f8b3e8043007400b8011149e0c3c2b181db078a13141ae84bd099606dc1fb83f517ee2f0c5f480c7010229ac01083bd15ee1c8c5fe846d158a331c22e85bf00ba02fc2c18c01091611dc56a8832817f2d2c5b9836506ba0a445fc860104ce247202ecbe917861a4c34884c5099637ac2c58bf91802122c2148477137d008600e801107ee005c5fb808116e60fd45f481b71786293c5c980211696162c33b8c00804307fc1d9876d1802160c5fc401d802e004400e8a15010228cc0708a6e803b007400b8a33142e031c07389fc803b005c07680e116ee031c52a40178022293c2b181c10b4a005c00e8187004228bc30280bf00ba288a05fca17145e0d941ae84d70b0a284c30e8a370522080c56d405d8022076c2d2836506aa007413083c50ac6293c00b8187004228bc302853f017e020c50b856507b60494509805d040628e42c18263147e1d042808a08824b061c00b8021145e181400881db0b4a0d941aa801d04c2293c2b183c50d26))) (q (ReplayFast.packedGroup 6 0xc7c648853700d5005e68180171a120fb43448d10802f005c01087730649008600b8c3100a2340c00a8d05160e008401280690a6e051c1838cfd1a2e33ac2b883e101be1d4462f8db30dfe09b2012c017064900865838b0b0422085c6758cfd0086302c36e827b05c2363200bc15100c6376c2c087b507422c1c1e18ceb006e340c0e180151a0a333c19382c7003e0fc46868d0900b6005c6488537010633f462f820b0179005e00a8d0508560f743a88db30f86036c099875d19f9005600a8d13004a08d200ac0251862005c0a88021002a33d2010c0251862333c03387590aea005c11f815b1a0500560138d09002a324402b802b19d600946188d0d00ce1d5c3c6802119fa151400b8b1b02b6345c1e68134802b00ac67580271a1200946188d0d00ce1d5c3c6802119fa151400b801519ea054458d815b199e345c1e682fa80cf009461883f51a22009c684856b002e1e94022c151199d00ae00b8437004a30c41fa8268804f00941f58c30804b005c0138ceb004a333c0e0831f19220cfc0d04025802e009468983f3004e33ac65180730256059a013c0251a26009c1f48d08804f00946898073004e08340fd8cfd07fa33d2013c0251a260fcc688805107b6009c0158cf5008a333c02e80790d9e1b3437f8cff0f4a0f742b88d1700ce32442158d0c80cf14dc1468cfd1cae06a40994045805633d400b80251a2601cc6868325038614dc19f8de519f900ae6868027004a344c1f98d111cba333c06a8c9100ce00aa012cd0d004a33d406a8c9100d20114035c0ed19f90096039802500d633aa012c085004a005a042c0171a060bbc0f28cfd19d6021462f824f1c360b8a022c017008a2c1c165821d042a340c1d98cea85970b2c3bb8d1685970b4c68480730b22100c028801708ca343409a80e10a7e317c165813285a70f9c21142698cfe3442035cd0d002a0c92012c56315ed005e00b8d03004a1a1c68940478ad60b4c684401784d2005c67e8b0705ee33d41fa8c3100d633ac023856307660d1c0348c5f01923242035c26905ee33d400b8cfd07ea30c40128d130a8a085403587771a2e0f9c6848d0d00a204d2035c06900d50c7e06a8d0c85ef0bdc675831f186200946898d0d002a08f218fc3f504d10bde0238aff1a32009433c8d1285a715b42b38cf51a2e01bc3bb42699a2200940e6c6851a25005e09283f5004a344c0928d11002e33ac13483bd039909a617b8d12839b19fc68c412585de30c2017c6871a05005e00b8c91004a344c65d802f041e0b4c0928133039a1e2c37f8cd10372317c11980410832381a0e6cc3103ee33d4689820f04d234240e680df0bfe317c68b808319c909a60fb8cf51a26083c134858d051a168c2f8412583ee33d4689820f005e181c0d486ff0f1604942b38309828e345a169cd1305a61bfc3c5820f0a8a34341ad831e85a7083c66881b90352317c11981330832389200bc0251a26005c6758545041e034c61883eb1a1234341818e4106b509a668b85670bfe049200bc563008e00946898b0701a630c41848063002e09a4684858700ae345c219879b019a1d4c62f8555018e0b4c099430981a630c40128d1319ea0c24384875707d634241818d0c85ef1044688423d81aa3242012c025046b0fdc6184025804a01ae0398324804b009402f8069186233d40358ceb02e30bbc11e402582e208d467583e91a120fdc6188025047b33f40d1ca110343317c042c0e11a19009611a8ceb07ee30c458383c719ea080465d8025009e39746908ccf08ea01e436685ef069a345c100804f00f21b342f7874505fa0c8413185110346068472b8297008e17bc190826318161b741c184390a2a021211acd0d046a33d429b8cfd07ee0fea11ac02b1a1901ae1fb8c3103f6009c033806b199e342472e817187e63442015c0151a260fdc61881fb004e013c01586cd00f100ae00a8d1307ee30c40fd83e91a1217bc67f843906421c2c04182630852317c68b802b1cae04ca00ac1f719fa0f3c62f808302e204cc3028015186207f42b685450b2a1e243b3831e802b0f3c62f81f719fa020c0b881330c0a07f42a280ab160a2c24013835f05ee1e2c3c482630dfe17bc0dc81cf047a08d4213801519c234221e7c3cf01c230c21e7c3eb07ea34440fe868b1a060554248805d0a3a143445f42e38d0234620fbc1f71a0a0bbc61882e3063f0fac68441f79a1a0c7c64882ef18620b8c68481f707e202f46898c5f0ada18443f6431f81b63432171c2ef05c630c2177c0ed1a190b8e1718d0c85d317bc3b3830919210b8e2bc81f70f0632441748d130a8a0d6c17187890ece317a174c1f70f0632440738c5f006a1d9c37e8743097e0fdc68242e38c220f3a003c2e91976001c68c831f1a720bbc1718d0305e6043610e8c30800f00c42b38543078218ec31a863d0ee2001c08642e999a634d468c82e908631a046814005881a167c2fe85670a860f042148431145a330419183cb0ea200140188ceb088232ec21bccd31a3110c6214859f0e861d1c3cb87931462177a1e6cb1b1a2e340c1098ceb0072378c099843107ea3414686840d0d0234646698c7905de0b8c65d82f3006208cc6608769079910c63458d1088471a1468844118d16340a200ccfd07fb14dc19243fb81da30c21efc2af1b250f561a1866087a300a424943cf841e) (q (ReplayFast.packedGroup 6 0x15b42b3802119e900366868de319d6003468b8b1b19ea007400b8d130ada18540098d190cfe34441f78d0906060a0c64840138c2a168c00a8d050066005c68985590c1a001c00a8d05002e344c2a18c7d025e102c62f82550b89003600a8d051bc633ac0198007002e344c2a18567001a31f42ca840b0f161e246d986ff19fe1e5c01d82331a1a04bc62f80350fda12140518c9100361d2c02a842d1a1233d41f7858d0f6a34440f883a10cfe0cb41318d19197617842ac815b02a2167413c862b064d003600b85fb1a25001e0038133001a004c618400d806e33d400b8d13160e2c2c10d821d042a33f4681800d19d5004e00b8d13007a33ac1098012807b001c099803719ea005c6898b071616378c063855d007217e467e8c5f03b2018412582191a060edc08580cd09c60a246484037802e344c10481fd040630c46758de319f9001e00b8d13002a34140038cfd0436080c1078219186233d46758d03000a317c066828f06123242002c3bd1a32005c6898b071616095c0f98d17000a34241f78268800b343400b8d13002a00146824007802e344c0038cf50412081c61880139a0605842114007802a341400b8d13000e33ac10a8c3108462c6c1f78d171a1200146864007806e005468280171a26150c58380130eee345c2fa859f076600fc62f808108261d1c3a48dd10f261b8414085af0466001a01bc0171a26340c1e6810c8027005c68980151a0a2c1c5858013001601a4031806f192230c4684821d1a06093401b824f048e317c13f803d010100de12681d303ae0b74294852b04ee07bc118810a801b15741288b4d03aa003400582e505ba121c13b85310462042c0f6402b802a3414662804f009a33d458f8cce8053005c0238d12804f0b1c22a4025802e344c2b680151a0a150c1ad86110f1204bc1748c5e803b00546828033002e344c0fe856d0a861d443ab8db30dfe1e3405480590372073c3c8840b08ae08cc2d582cd0c8217cc099864b1a31005e0128c31003a32ec0ad801d197600a467580251862005c67a8d03004e34441f88d090096011200ec01719ea00a4675802518620054682801d1a0607e4590802a803b005c67a802919d6009461880151a0a009c688801d0e8633fc1f880371a1100a60128c31005200aa01ec55f1a2d00a60128c3107e2342400b8cf5002a34140148ca3077a32ec68c831b0e8633fc01bca0d02aa0172014c6891a05009e01283f91861009600b8cf5002a34140148027004a32ec01b8ceb0aae00f41008d0719f900f600a8d05002e33d401480251976009c02783010a92012201bc04f0a9e07ec1804025804e00a40128d03002e33d46518ceb03ee33f401e8036809304c4099403d8aa6341a01bc1fb002a34140278048804f005468280270266152401e803719f900f601480251a06005c67a804f002a341410081f7060233ac6518cba806f0054682801719ea00a40128d03009e00dc6518ceb03f600f4024c3d11a3100f600b8cf5004a340c01b8ca319d6345c01381330b3e005468285490ae606ec1e0803d0c4a1ae43a187c31a1900f61768662806f005c67a8029002a341401381330a9232ec027830103f6068c6754027804a340c00b8cf5004e07ec1008ceb19fa18645148251068a0ae2013cd1700520094681801719ea013c00a8d05004e33ac6518cbb060235f42a686cd1a3217bc175834d145233f2013cd171a1a00a400b8cf5009e0054682854f060232ec0fb8cfd0c3215cc0708c5f04aa009c55082b68053005c67a80151a0a34440b88ceb03ee07ec67e8d0d01c2317c0148d1707da342421482e70092098c099861904aa0ada014cd11002e33d40b88ceb03ee33f468681fb002a34142bd81310c2e341c099852b0f860fb43a181dd1a11009600b8cf5009e00546828029040a387400b8cf5040a013c00a8d0500521b8c0128ceb002e33d4102804f002a341401480371a120fb46888e611a1a346402885210a92078c09982631cae00f468b82f1069a32ec67e87551422103c62f4051802a3414680832d081a103c65d8133155e317a01bc01719ea081402780151a0a00a401b87590da601e201bc01719ea08143a282ff0642098c1f2802519d6283438580370266395c68b834d0bba175467e8619119d00de02780151a0a00a40dd8549143a340401b86cf018900f6131801719ea28a472b88b519f900de20384f9199e070400a8d0507822c14584844b0792136c3b586c509020cb465d803700861af403f80b5030e3242012c01719ea013c00a8d0505a232ec01286cf1b66009c6864037889a03dc0874027802a3414191840b002e33d40fb8cfd01c21f0c62f8133007a0c4c11e4025802e33d402780151a0a08146624017802e343461880ed0801005e00b8c5f004a32440678d0c804b005c62f853719fa039c6864017802a341458383c319d6153c0318ddb0b021ed41d082fd002e32ec01a80250a6e051c14280f507e234241fc81391a22333c02d8026804b3244012803707e2342201bcccf00a600546828b07078633ac2a785810f6a0bf400b8cbb07b6009c015c3f91a21009e02e80f8804b00546828b07078633ac2a7801719761b9468183f11a12055c688832d16421d0c1058cff19fa1d2c010cb1b1a2d005e00b802118620fe41f88d1102a2017200bc0170042056c61840219a1a) (ReplayFast.packedGroup 6 0x1ac00d807900b60e74040834f017e0d0c1ea805d0002038c074806300c206ac40d82a71025018e283805312ca0294612405d817a0a9c02e401b80d6002414b807906fe1b7c330801b073a2894031807f0002038c0748085015206ac43a82ab108102161ce8a2506fe07d4087822b0dbe198428382df14421cec4b280b902a63094019809b0082024c2378117188d01fe07082ab00b9018e1ce8a2503ea043c115829706fe1b7c0b9829b1a62350407681170b9604440ad80f500c603a451d811c80c72c0c08e401b80120a5c03c837f0dbe198400d829f00c601fc00081ab010a002414b806b069e0d1414d8d41022e172c0ad80d281c327ac32a897081a7034c06b80e9018630a2069cc2f01a6030c64740bd821a23ca054c8350556204a042c8230542204a031c063109501fe07c82a100bb225432a88c48037006c44582ab1245006e15282a11181001609b81110009002602e80e111e2021405e80a901e221dc03f88370356006c49282b1069e0d0c004401b8356006c4f6407f90ee05bc6ff80bf0702253449289ed1a56271c03f8371044a0e5434789730bba2612078c085017a02a402e80e111e200dc1cf8a210ebe014c0b588371bba25cc05280f113b2253408384df057a1b9c07b892505620d3c0a98c5081ef0ddc0b68225071e094c34789ec8037006c4e340e180ba02a41bf89ed017a0acc28c829f1a56249443b89730cc202bc32a80c3195d02f602e80e08153017406f409d86e6060a042c05d00cf019c4f2405d80d601e404e8085073a02a404082b1069e365c1a183d500ba02ee255851c80bb172c08b811900ba357a054c06b0102014c07b40939a6e176a042c09d00d601e4049808100a6030c03f80a9010a06ac05d86f30bd602f2054c37f056634ac3308c85195e01760d5805c814712bc0944093813a01e404080f7010a06ac05182b3017a024c05440a3810203dc04e8085014602bc0d5863881ef01ac03c809d02f60e7c510829f02d6377405280f1022e172c62e8c710a3a03ac0ab8c22813b027403c80f7017e020208ecd9f120d03de035807901ee014c04e829b1bfe350408b85cb018601fc647851d196605740758c2881ef01ac03c811d013a01ac03c829b1bfe0e0408b85cb0102028c0428d2b015e19840618cb7195a03dc15981690179047601b809c80f31abc03c41198b9633ec08bc63d0c76251208ac3871331043e15681b680d71ab4035410d8caa236203fc07f109602cc434410b8696040e7328e2081f3249c32a88fe80bb017443c40f7936219544af40f181e2023c046881a81e32394045882c81db046404b8a3481cf0aac46140e193d21a8c4f640df93261a9c4f640db8542230a06ac8f1054e230a004c00913d9033e3488dd8818f1e4c063404d809a1b02066c04d0205031e026876e818b013429340bd8d3a23ca05dc0f1124e1c144e440b585621694001855106fe07d41158ad1056a16dc2c0859b004a1a4408540a98d3a26c2049c5350dda1c5c04980a38d3a249a04ec69d1071024e14e82250769021634e887881031aac34e89ea80ff02bc058891080f31a744ca4073855e0272018c031074d01be15e850480db25bc330851f00010026004897280d71a744f340678d4a27b2031c2a11081018642282a71081017632a885a80b7016c46982a71115016e14e82a11109016616188bc80af37540f6806d189501561d28365034e04dc0184045805e0112029c4e90a45001e0e98d39000d0026330800880a31664311404f874a00c40d2404d809a0a2c402828b0d3a1ffa026c6a5009900761cf801d19110136145880b0d5a2012025c4090055012602480b3015e21b2024c9150162213a023c2bb0d6a0aec35686a5133d01161158351058e097c1ef803f003d00361e984ad09da04742478021163a11442278029012600342cb84048087089414e8272807b0a741128415085e0ed201dc387031d00360068354806f00341ae4033801a04f2018c00d017500be006831c805b003418c402b801a0452014c00d062d00960068278803f003400f402189a213241b7401d896e069a00dc5dd04cd0036145800d10121a943fe40178a0e385200ac4eb0949004e32b8000801b1ab41b340098caa0002003c1db008611ba000c0171a2600bc00b801500020ffc618800700121e34195802a8013005c00a800919fa00a46868d05000e32fc689400980020492002c19d034d000668680010266003467e800519ea07dc67580390382005c689856d000e00546828611025e00942738c5f1a12324404180ad04b601947128e0f0836045a000c0171a26001467a856d001a33f400380151a0a150c303859504ca1e2c6488db300be020462f80831a1a33040008e970011001600b8d13000a15ac68483ef1a22005c0e64005801a33f400b8d130c1e001400380151a0a005c68985430b2a31f43c4840b19fe3434206812f0266317c00983ef1a120c0c64887ed1c4a096c6754013802a341400380171a2600142a185951a1a04bc62f878b1b66003467e8d110cfe34640288ceb0fda036c6484005802e344c00a8d05005a00c40198c5f197633ac66980c71a3204cc0028430801b001c00a8d05002e344c2a1800d02663434302840d0026165463e812f0f1600c40198c5f1b6632ec675824f0796386c68c845902ba3442009c0171a26)))) (q (q (ReplayFast.packedGroup 6 0x3c62e985dd13a103564ef877512d902a604280a91af6218c48488e1015e0a741128157131102a6042886312122604054812111c2010c4c440cf8ca60a741128122815326044c784db03fe2622042c99f07020a6c69588831262278c02e897e80ff25dc02ec0af0285016e01489ce809700a439f4049805221f4495806d119625e40578164805f0d146b84011855e08ac1d080cf031e07ac008802f04bd011642880b3015e21ba014c04b00b600a40ce804500920d146b880f0808b00a4024837d068a1a5c08e804501ee064c1198103020e013e1a2837d02363774695812f02c60d5c1794049821a00a602d804b005201241c08d2b036202fc166805d023a045c0bc829f001219844d980f1010a015c0bb4049805206d408340298a16011c01480d50012013c158839d1b7a05e407a4029805202a402782b1073a36f408380f301e201fc02440298a16011c02780bf0052012c079c04f06fe0abc06a829f0dbe017411d81168053142c0238029020e00240bc80f281eb041c079c0f100ba03d421f80b1021e0a1a03fc43f01e900a63528029020e03c427a807f032d00a608384d9009e0ac40788e1701161bb437587170e4e12b41e98023005218cc09b8084809313d4024404f80960474166804f070203cc14f89b31a560214078811700ae04a2027c0f3053e013c26a8085020e03c415081cb06e61f1470b40f3810a01741d480af0de61bdc36c871f01e603c471080fd020e377c08b40f386fe0acc06a86df02c2045a027c04f01e60472027cd7b009d03ce02781a30f7a36c414b808901e2021407a8371039604ac36480f28347013c078808500ba0dc40e581a3075106463268d350321068e3798713037e04aa0cdca0f06522c32027c107023a013c02e8107053e03c41d580f4809f0ea437986d90d9602a426c82cd07521bcc36c804e809312640244197893a01220c7c2af1b4501be198806e8317193469a818a830f01846f0801e83030af411281cb03be0cc4588873282ef072c0ef86571a3d0586198839502c1059e346864308c1059615e833102c900c615e8030820706b40814059868201620b2c39102cd03f61c7819a801f074400740b58c2602d207bc2cd01ed027607e818e809f12b41e98181013a04040448165098e15640274165895a131c1b7844f0c8d04de19d81cb054e05da08cc5590c8d03fe0588988817b0af419886da809f10946e34021895a0082018c331062900162698005026e00c40194005874a013c0d38111000a130407f4051834e014408c403982c6059405e803905f1040e081848c829f0df434b412f9b8a270c4ff8485029d01260cb8048805313b43df8a0b083a113c0144119834a069c707856880a315a402080e6805b008c01480510059042e097830481ef0024022c045023a061c08c805c808b06740d8819d023a03dc02289c309ee041c08580f0822f1a9408b40a98d5a02a20d0c29d1c2506760c3805c8337089414c8dae832f1d84710418f8c62071a0c3c10d0332012a07ac6a501e9060e01a8e0e82f70af41c7824881a7034c100821b18c505c6137824282d70cec64b407780ee1c840cb4167825a0c2c0cf4161857a077c23f812d061503fe1a880fe82bb0af40a841578ca6048a0a8c6bf0e52018a036c92b12f2077c465401380da0544330801312f1054633087a10001052613887b282730ce409c41478692066a0a1c4ef13e2067a09ec2bd0d1e1ce439886990e561412066c1cb112d03161d18388809b0334062804d057e0b5a09dc37309be190416c411f8de6067a089c113023e007a09cc33d112104d62e88d8082631a3c329844b0e6a1a6a097c22f003d03de35280f682570a641604129839604960ef8cda821b1a94086410f854e0212078c6a5021d008e2f280f08023004401141078d4a041a08ec6ad0d4a24c208cc6a5008a0e2c08741178d5a25fa087c6ad11f104363568956820f1ab441f40f9872e1a3c4ed40f58d5a2752078c5970c41003e005800e81ab011400440bd874a071204ac1ab0f31012626c8236804708ac0114003800603c41a940458096146402280bd00960dfc70280c2808b02f4024804b01aa016c2df86230c3e0fe41f883f70842026c04a829500c2011206ac0bd01a901160228490817b012c159805b8d621a9435689f48093012c1bf805b00920eec1cf80c306fe0eec1cf80f519161a9405e40858d4a1ab446840498096016c159808502f2030c64580490d5202f207bc6ad137903d6352807e808b366c2c18e42804707a4022802306d1003e007809281e316945364045859207ac02240e7896e3922070c52d1b4101c61f18070804f052401340db815e036a05ec0e1015e02f2070c8710166214a06fc2ad04560dfc6a381e681b702c448b40d580b612ca069cc210406306a05ec0b1123100ee116803a81531a944f140979c3224f431d89388127071c2998e7e810f12e463a4085888e10fc22189a280ff10fc03f4081812201860a180608037024400d407f8886269a03cc22b055e0972035c4a70e6d018e19b850480c304ec00f405b80b606c402ec6a50d5a220a02dc179009500ee0488087097600ea025c50b008d00b6016861e8043138426880211406012a00dc097003d0026004801b01aa016c00d800900ba0e7451280e713d1017606d892480b7037c00dc009052e) (q (ReplayFast.packedGroup 6 0xb140898038802700a4009413980521eaa09bc029102104d601487dc826300a4281412f80521d8a096c0291b6904a601487fa824f00a44264123805224a208fc02913690476014883a822f00a44d04115805220a2088c0291265043e0148960821b00a44ac4107805225da082c02912f1040e014896a81ff00a44ee40f98052219a07bc02910b903d6014885481e700a446b40f180522502076c029129d038e014895081b700a446d40d5805223d2066c029108d032e01488e6818300a444840bf8052221a05dc029119102de014881c816300a441e40ab805220ba054c029104d025e01488ca812300a4454408780522732040c029104901fe014886a80f700a44a14073805221ea038c02910f901b601489b680d700a447b406180c2083c10a8a1680c328bc1068b72804b1a44349802480bf00a443e81ab1079017601488ec80ab00a446d865b11dd010e01489b5139a27cc0218928807700a409c401f805204e449d833b1139005600e85190022002400a805d003e00740768011001205e41c3803b0da203840ec804b056628941ab835904ba0244030818700f6030c038401f803a03b4008800902f2017402a8111003e0044035800880bb0044253800880770e1c695401f803e030c01d4055822a0e1c6bb81890102021a018c029125227cc4e6876304e900760088009002a011a008c011003a0ec40088dff008d004600e8031017e004402a869d0d56255202ac9530d46255a018c01100aa004401840558d5e01b2018c07f1279005e28380548023017400e801107020e746a083b902be1472008c05d01760174008801700621a7435380a88063017c357897f0062220a02fc86512ba26444c580b10285004602e80bb00221a7431e86af00ba1d7c27585cb1322219402f849b11c601cc450401180ba02ec00e805d0ebe13ac2e580b701561a9c4c78863012e262424d816f0732227c00888e100e7062c0e584af1a85004627d8073002226042e684db080e04c2055c75f133e02ac44140b7816e1a8c353899a816f267c35989f48157172c0d786a713c6190424d84af1a1d00460b9838707b2024400840a992b6218c19982bd01fe359202ec01d009f011c05f804a806f00a44f94031835e08ea00ec031003a37fc01b88fd0d3a23ea01bc01d0062013c02e829b006e37fc6ef869d01510176018801d009e377c14d80371bfe215c49a805d129102a642c894b00ba24da027c04f0d5e013c00e80311bfe01fe34e893e809f00746ff8031009e01b63538956809f37fc49e401d803a00be01480ca803b00c4017801d008e0e7c6ee804580521cba00ec029006200bc02784750a06033c3308047008a046c1a2801d12ee355411c88c8808b00a44a884fb128602cc022404f8052387c3bf80ab096e13cc6c589511286194c1cb80458bba1a6c3d9871f0d8e068421a88df11ad00be0148031016e011414d806d08ea1cfc017804e80db00a406a8946808b011403686af01510116014804500fe21ea05bcddf008d01b601480c1008b00a4022829b13b901160668045005202da022c0291266215419a806d0cae051c02240c181b60e1407180c1035e063443940e38052049a06dc02909690356014893300ba2152066c029132d02de02481af10f502a6014886100ba2562036c0291395012601480c0806300c400b8029009200c41668475008e0d8c14d83d50686172c3d580cf00ae355c34e806c810b03a462340498062021401b804901522422042c0291252012602480170061012601487a3005200c416684750096265c4f9838105360a7c1b187bd1a56194c3d583970b9623d419783d5052e25dc1b88225182a04f4464403180621abc145804880bf137422584eb070e35dc0808d7b09fa05bc4c1849b02ce101c4c54049810a011c014803102fe00a414d82cd0062172c3d580d508ea377c05b80490cc2004c067805e816f00a448d8def12d5012606b80290092050c480404987020b3423a8661019e26cc0248d49016e00a406640d7805202c4057891281ab00a414d847505661eac2e582910cc2004c0678d5f00bf035c07180e9196e31dc02f8c46819f00a42e140b7872a05bc1ba868d025a0af432d819f1b021bcc37b86f50d7e1c7c395826b062102160428031019e1a744974085806202140678880810b021405b8030819f1aac01840b785361aac05b869d13c102de0578381028634ac1b0408580621aac34e899c80bf017c704403180620214054c6a712610216018836b06721a9c441804585460e340d783af091900c60548381053600c448f885101b634ac0a18902806302140548045070203c40618d2b016e217c43785dd006102de1c08d2b072e1a3c0b780db01aa033c05b82bd033e205447540cf92d2033c46e40d5870234ac6a0829b08ea35ec1598661069e054c06a896312d20a4c4b640f180520e0443d80af02de03c447a8d2b12ee03e408f40f180520a6c4ee82b30522050c4bb40d5825a196c63f40cd819a236a022c0a9070202140798085015203546bd83811a56030c2f680f101ea21fc424804510be2a9408240f581e217b406d8d8112d232c44bd40d581520e0404280d501e724b44288d2b1206036c09a891681ab0214054838101aa21fc2e98d2b10be00c6018884281ab0214054829b070202bc69580d501e236044b1829312d1) (ReplayFast.packedGroup 6 0xa5c006802b022a0e3c15e83310f521f1c38687110e3a087c09580c901f9003602c813105660084004800706ea016434682970036022c12087110f521c6437784df020613940c28253059e005c2d2800c805b030c652401b8036009e0378006804b01540354023856200e200dc009000e072c15980aa8017022c09586e908e50026004802113860092004c00700b20acc14b8009009202a40798473044a1b9c38d800b01c50026159805905620a5c01180c101e602140bc800901c6006c01c8110803708940ef801b00f500960228006804737741cf805f073600da003c021004603b402489c3000d008e159802101aa02ec02c82cd03960dc4012812b0e2a1c9c01180070536127c03181391acd001e15885f3000600e400340238566008406a83710176072c02c82b1059a009409587190dde1c4437885f30006009c08e8a0709620d2c0398e1f048a008a013c0bb056603540e582cd00750096044808b1b620472010c28b0566004c14580210566009402c8297015605a401e863d00f5009614582b30562010c06a402398a634bc699832918aa316c1048c1880430a2c08b82b30516032c00980f106e202440e58021044a0ac414b80b3004600a41c089b3018603e45408c81017a043c1a1816a80470084159828b0196004c07883710122072c1128297011e04ac388871b0f9201b2010c28b00b1007e15880c2803713e42ee865b006100660c18c6e801b0034010401786f205c2009c013008e0d141c282a88027011c1a280170332017413183450026010a00bc0490f820192009c0490f821a7402f400b8f9201ea002c009000a0e9402382b10082365c0538c4d0cc2033c03e80b90066069c25b84c3083e33241f583f50272172c0848d6908f23362002c0050836002c7008013008d002e0058013800a105c20d85bf0b7605d402982b100261424011801f0059004e0148a0305620e9400980350306027c00c810a8027198406782b10001002e2578046800b002c0a080170cc2033c009801b008e00141d282b1002a00040aa80508037033c3308005008e0ac44c680150042172c09c8d631ade006c07782b11abd002e0a083a500160f5c04c80350136388c073805102b212b40518025008e0ac40138040804b053c023401f804a114a000c01f000101be34e809680bb012402c898d00b9019e06d80bf00de03ca031c0bb067603b200fc01f01d203ac6ad401f988203bc621401580960acc00a837f05661b7c14f801f00c300dc02f401f853e0dfc15986df003d00566b98014809b007c023804182f2004a00fc01f006e02c200fc01f007f00dc038401f803e041401bc69d0d46000a00fc135026e012402585f300061a341bd869d008a011c15e863d00b6133404a86f300da1b6439286bf08e63644111806b0392007a018c39702921a6a015c11503be0202007c0d7024e02cc03f4007823a06ac03940038176041c025804700060d140a780370246195415080308007012c02380bb020e0cdc07682bd006e1954003823305660dfc00a811d009a0e74115808d027603fc0018061001e097c03c801f016a16f40508305010625d46fe802b008200fc3308e0d0e7900fe6a2821b186d003e025804701da041c01b8655000e00540268233023a0acc1bf822b011a0af405d8337027603fc0018061073a0dcc0b6839301ea04a400780ad007e076429e852901c2178c09985cd010e13fc34d87af0f621c9435f872b0f4e168418686370b620784063400f873a0acc1a981e701be096405a86d7001e034a030c22b073a0dfc15983bf00c2018c1a981e701be31bc317825880c70c3c056803f0bb6076429680e117020da404e80fb038e09f43c7406185660efc115839d06fe01e4589801f1a521e3c6ca400384560e741bf82b30392097c03c801f016a1e3c0508003060a25d4030836901260652026c0ed000e005408e837302da011c1bf82b3020e00dc32a839301ea0af405d8129024604bc150806302a21ca43968223044e08a436c87250e1e00440e4801f04ba047c05080d103da06ac3ec8d4f00e605e41ea401186e60af419b87a705aa088410f863f0b2601d40264007820e03b401b8655072603d415e8047017603541b881cb000e048c11280f702a2022c0b7811d005201ca003c0bb01da03540e582a7006e011c08382b10022019c003811d07020a6c4d985cb0272349a003c0bb01da03540e582a70caa0af419b808b027603fc25180071a4620ac694867b078a349a008c0bb01da03540e582a7020e00dc32a84750022198408e8d290116193463740f780c604ac38b872c811f03dc04780ca811b0354044808d04c204b408f40c5819a00a4062405b8d3a016a089c69d0161043606a80ab8d3a01aa047c08f011602aa084cd0f18e603946b540f7811a023c06240f58d1e1a3401b40c5903e1a74410405980b200ba05bc0f703560452042c0a9035603d2032c0cd035602da02cc2b1009500ee1c089b30536172c09c8ce8807334ac1a18351018900a60bc80110011009e06786610272172c0428d5e803f0dfc15987788037006c01d801b075a012200dc32f003e2c5c0248337021a0b0c01481b30022046c1c2836d1b8a04846c58009004e18a425c84b7028a006c24a806502c500a616180c505ea04fc3bf8e1f029a04240a58059098202e4146858b050a))) (q (ReplayFast.packedGroup 4 0x17cc001839b001600541a18d97014a023c00640118012002c00a8013014a023c008801718da172c2568c690cde188c1e28c6e802f00240058015011e004434a8c6a8023004c0058539023231b409c867b095a31a2006c06318c9002e0258297008e37a42f98003008e002c153806e8017005408640098516001e159829700b20024166801b004e001c0de8225044e08a4005819302f2008c062802501b6019c0ef87290e5a1c943878010801701640038225003600241668021056627dc06680af0016019400f8c80801701641598007044a033405782b10042002416689f700360a6c2e581390059001e15882b3004200241668027000e008c4fb83430036030c007816a800f009c00d800700120b3401082b3001a00ac4fb82b30042016400380090036005c01382b1059a002c0f6806914061df403b400b806218f4005403181b60194092400b86ea00c405b800b022900c61c781808057016400b83750d1a0a5c278829b191236c4080808900560cec0bd82db1afe036a015c2cd0271005e166813709e20e0414d81910b9604e4595400d804e006c00482cd05660ac40148057001a05b40158ae703362c3406e864d149900360bc8027000e00241ba868d00b20acc00680db004a0e3c0ae400d8052009c00d800700120dd434680590562) (q (ReplayFast.packedGroup 3 0x12c02380070002003c6f4804c8003011c0258007000600140048179019e19840004005801e004400480048007011c02580071bd2000c0078060800b06ac01f40038096011c007800d000e004400a800b001205e4002802f0026000c06c80cf0cc20064657400380160024023804b0be6000c0038015001e319c0c18cab0166016a009c04b008e001c2978009002a002c00b817d01ca03cc06d8cc30666056c6ac400f8026011c007829b0b95003e02780470052012c003829b0272003a00bc089011636c40084009808e012c0048de8801f030c005800f1959004e4e18013002a0072008c1130239003602380090022) (ReplayFast.packedGroup 0 0x3095e0002001c51d0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22721 : (runProg 6 (evenMask 217) (s22721,get4 s22721 0) p22721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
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
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h60 h64 h72 h76 h80 h84 h100 h103 h104 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22721 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4704 u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z995,Z5960,Z995,Z995⟩,⟨(R u100 Z1868 100),Z6668,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2850⟩,⟨⟨(R u1 Z195 1),(R Z5309 u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1182,Z6115,Z1182,Z1182⟩,⟨Z2212,(R Z7068 u80 80),Z2212,Z2212⟩,(R u60 Z3067 60)⟩,⟨⟨Z459,Z5527,Z459,Z459⟩,⟨Z1368,(R Z6336 u80 80),Z1368,Z1368⟩,⟨(R u45 Z2397 45),(R (R Z7436 u80 80) u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3495⟩,⟨⟨Z694,(R Z5723 u126 126),Z694,Z694⟩,⟨(R u93 Z1529 93),Z6486,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2605 113),Z3767⟩⟩,⟨⟨⟨Z35,(R Z5101 u127 127),Z35,Z35⟩,⟨Z1011,Z5994,Z1011,Z1011⟩,⟨(R Z1973 u104 104),Z6725,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z2891 u104 104) u128 128)⟩,⟨⟨(R Z295 u72 72),(R (R Z5372 u84 84) u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u8 Z1207 8),Z6150,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u100 Z2270 100),Z7089,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u76 Z500 76),(R Z5571 u127 127),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1406,(R Z6372 u104 104),Z1406,Z1406⟩,⟨(R u49 Z2490 49),(R Z7504 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3542⟩,⟨⟨Z767,(R Z5791 u103 103),Z767,Z767⟩,⟨(R u93 Z1590 93),Z6536,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2688 49),Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5202 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,Z6030,Z1116,Z1116⟩,⟨(R u8 Z2040 8),Z6827,(R u8 Z2040 8),(R u8 Z2040 8)⟩,(R u60 Z2962 60)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5404 u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1267 29),Z6208,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2318 109),Z7209,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3327⟩,⟨⟨(R u76 Z545 76),Z5620,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u76 Z1442 76),(R Z6418 u104 104),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u49 Z2524 49),Z7546,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5819 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6578,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2781 u126 126),Z4170⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5263,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1145,(R Z6070 u104 104),Z1145,Z1145⟩,⟨Z2159,(R Z6951 u104 104),Z2159,Z2159⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u8 Z366 8),(R Z5462 u126 126),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1341,Z6284,Z1341,Z1341⟩,⟨(R u45 Z2337 45),(R Z7402 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3417⟩,⟨⟨(R u76 Z611 76),Z5675,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1495 93),Z6454,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2557 113),Z7725,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3684⟩,⟨⟨Z945,(R Z5849 u127 127),Z945,Z945⟩,⟨(R Z1789 u36 36),(R Z6620 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2810,(R Z4552 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4730 u126 126) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,Z5968,Z999,Z999⟩,⟨(R u109 Z1906 109),Z6682,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u64 Z2854 64)⟩,⟨⟨Z247,(R Z5331 u84 84),Z247,Z247⟩,⟨Z1191,Z6124,Z1191,Z1191⟩,⟨Z2235,(R Z7073 u80 80),Z2235,Z2235⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨(R Z480 u12 12),(R Z5540 u126 126),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1380,(R Z6343 u80 80),Z1380,Z1380⟩,⟨(R u109 Z2421 109),(R Z7459 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3505⟩,⟨⟨(R Z718 u80 80),(R (R Z5730 u103 103) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,(R Z6502 u104 104),Z1553,Z1553⟩,(R u113 Z2615 113),Z3793⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5133,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1057 29),Z6002,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1983,Z6745,Z1983,Z1983⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z299 u72 72),(R Z5385 u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u8 Z1215 8),Z6156,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u100 Z2279 100),Z7107,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u64 Z3272 64)⟩,⟨⟨Z510,(R Z5579 u126 126),Z510,Z510⟩,⟨Z1410,Z6386,Z1410,Z1410⟩,⟨(R u113 Z2506 113),Z7510,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3574⟩,⟨⟨(R Z774 u80 80),Z5797,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1623,Z6546,Z1623,Z1623⟩,Z2748,Z3875⟩⟩,⟨⟨⟨Z88,(R Z5220 u126 126),Z88,Z88⟩,⟨Z1124,(R Z6042 u80 80),Z1124,Z1124⟩,⟨(R Z2051 u36 36),(R Z6886 u80 80),(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u8 Z354 8),(R (R Z5410 u84 84) u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1293 93),Z6220,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2322 109),(R Z7294 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3337⟩,⟨⟨Z554,(R Z5636 u126 126),Z554,Z554⟩,⟨(R u29 Z1469 29),Z6426,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2528 49),Z7564,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3637⟩,⟨⟨Z883,(R (R Z5827 u103 103) u127 127),Z883,Z883⟩,⟨Z1729,Z6586,Z1729,Z1729⟩,(R Z2785 u126 126),Z4236⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5286 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,Z6078,Z1158,Z1158⟩,⟨Z2183,Z6975,Z2183,Z2183⟩,(R u60 Z3054 60)⟩,⟨⟨(R u8 Z370 8),Z5477,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1347,(R Z6298 u80 80),Z1347,Z1347⟩,⟨(R u109 Z2357 109),(R Z7408 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3452⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z5685 u103 103) u126 126),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1499 93),(R Z6462 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2577 49),Z7794,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3719⟩,⟨⟨Z979,(R Z5858 u126 126),Z979,Z979⟩,⟨(R u100 Z1847 100),Z6632,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R Z2835 u127 127),(R Z4616 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5068,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,Z5978,Z1003,Z1003⟩,⟨Z1940,Z6694,Z1940,Z1940⟩,Z2859⟩,⟨⟨Z281,(R Z5347 u84 84),Z281,Z281⟩,⟨Z1196,Z6132,Z1196,Z1196⟩,⟨Z2239,(R Z7080 u80 80),Z2239,Z2239⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z486 76),(R Z5560 u103 103),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1386,Z6351,Z1386,Z1386⟩,⟨(R u64 Z2454 64),(R Z7472 u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩,Z3527⟩,⟨⟨Z722,(R Z5737 u127 127),Z722,Z722⟩,⟨(R u29 Z1565 29),Z6510,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2628,Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5163 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,Z6010,Z1091,Z1091⟩,⟨Z1994,(R Z6791 u80 80),Z1994,Z1994⟩,(R u113 Z2939 113)⟩,⟨⟨(R u8 Z309 8),(R (R Z5391 u84 84) u103 103),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1236,Z6182,Z1236,Z1236⟩,⟨(R u45 Z2297 45),(R Z7148 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨(R Z534 u12 12),(R (R Z5586 u126 126) u127 127),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1415,Z6402,Z1415,Z1415⟩,⟨(R u113 Z2511 113),(R Z7523 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3591⟩,⟨⟨(R u8 Z786 8),(R Z5806 u127 127),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1637,Z6556,Z1637,Z1637⟩,Z2756,Z3883⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5233 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1134,Z6052,Z1134,Z1134⟩,⟨(R u109 Z2116 109),Z6905,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 Z3002 60)⟩,⟨⟨(R u8 Z358 8),(R (R (R Z5417 u84 84) u126 126) u127 127),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1321,(R Z6234 u80 80),Z1321,Z1321⟩,⟨(R u109 Z2326 109),Z7310,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3357⟩,⟨⟨(R u76 Z593 76),(R Z5646 u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1485 93),Z6434,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2549 113),Z7586,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3644⟩,⟨⟨Z926,(R (R Z5833 u103 103) u126 126),Z926,Z926⟩,⟨(R Z1736 u36 36),(R Z6602 u104 104),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2795,(R Z4298 u84 84)⟩⟩,⟨⟨⟨Z139,(R (R Z5291 u103 103) u127 127),Z139,Z139⟩,⟨Z1170,Z6088,Z1170,Z1170⟩,⟨Z2187,(R Z7013 u104 104),Z2187,Z2187⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨(R u8 Z374 8),(R Z5497 u126 126),(R u8 Z374 8),(R u8 Z374 8)⟩,⟨Z1353,(R Z6312 u80 80),Z1353,Z1353⟩,⟨(R u109 Z2364 109),(R Z7414 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3460⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5694,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1505 29),Z6470,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2587 49),Z7825,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3737⟩,⟨⟨(R Z985 u84 84),(R Z5865 u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1854 100),Z6644,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z4644 u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5087 u84 84) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1007,Z5986,Z1007,Z1007⟩,⟨Z1969,(R Z6716 u80 80),Z1969,Z1969⟩,Z2879⟩,⟨⟨Z291,(R Z5364 u84 84),Z291,Z291⟩,⟨Z1202,(R Z6140 u104 104),Z1202,Z1202⟩,⟨Z2243,Z7085,Z2243,Z2243⟩,(R u64 Z3216 64)⟩,⟨⟨(R u76 Z496 76),(R (R Z5565 u103 103) u127 127),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1393,Z6362,Z1393,Z1393⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z7486 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3533⟩,⟨⟨Z745,(R Z5746 u127 127),Z745,Z745⟩,⟨(R u29 Z1569 29),Z6520,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u100 Z2666 100),Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5182 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z6018,Z1108,Z1108⟩,⟨Z2033,Z6806,Z2033,Z2033⟩,Z2952⟩,⟨⟨Z340,(R Z5399 u84 84),Z340,Z340⟩,⟨(R (R Z1253 u72 72) u84 84),Z6196,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2314 109),(R Z7188 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3318⟩,⟨⟨(R u76 Z541 76),Z5601,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u60 Z1426 60),Z6410,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2515 113),(R Z7541 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5812 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6564,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2770,Z3946⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5246 u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1139,Z6060,Z1139,Z1139⟩,⟨Z2150,(R (R Z6938 u80 80) u104 104),Z2150,Z2150⟩,Z3012⟩,⟨⟨(R u8 Z362 8),Z5448,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1330,Z6260,Z1330,Z1330⟩,⟨(R u45 Z2333 45),Z7395,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3397⟩,⟨⟨(R u76 Z601 76),Z5658,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1490 93),Z6442,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2553 113),(R Z7635 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3651⟩,⟨⟨(R Z933 u84 84),(R Z5841 u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1763,(R Z6610 u104 104),Z1763,Z1763⟩,Z2803,Z4345⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5302 u127 127),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1177,Z6096,Z1177,Z1177⟩,⟨Z2198,Z7039,Z2198,Z2198⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5508 u126 126) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,(R Z6324 u80 80),Z1357,Z1357⟩,⟨(R u45 Z2393 45),(R (R Z7426 u80 80) u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3465⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5701 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),Z6478,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2591 49),Z3756⟩,⟨⟨Z991,Z5907,Z991,Z991⟩,⟨(R u100 Z1864 100),Z6660,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2844,(R Z4689 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4706 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z996,Z5962,Z996,Z996⟩,⟨(R (R u100 Z1869 100) u104 104),Z6674,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,(R u64 Z2851 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z5312 u126 126) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1184,Z6118,Z1184,Z1184⟩,⟨Z2223,(R Z7069 u80 80),Z2223,Z2223⟩,(R u60 Z3068 60)⟩,⟨⟨Z465,(R Z5530 u126 126),Z465,Z465⟩,⟨Z1369,(R Z6340 u80 80),Z1369,Z1369⟩,⟨(R u45 Z2398 45),(R Z7442 u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3496⟩,⟨⟨Z695,(R Z5724 u127 127),Z695,Z695⟩,⟨(R u93 Z1531 93),Z6488,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2612 113),Z3769⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5109,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,Z5996,Z1042,Z1042⟩,⟨(R Z1974 u104 104),Z6728,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z2892 u104 104) u128 128)⟩,⟨⟨(R Z296 u72 72),(R (R Z5382 u84 84) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u8 Z1209 8),Z6152,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u76 Z2272 76),Z7091,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨(R u76 Z501 76),Z5573,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1407,Z6374,Z1407,Z1407⟩,⟨(R u49 Z2494 49),Z7505,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3543⟩,⟨⟨Z768,(R Z5792 u103 103),Z768,Z768⟩,⟨(R u93 Z1591 93),(R Z6538 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2708 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5206 u84 84) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1117,Z6032,Z1117,Z1117⟩,⟨(R u8 Z2045 8),(R Z6861 u104 104),(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2965⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5406 u84 84) u126 126),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),Z6210,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2319 109),(R Z7230 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3328⟩,⟨⟨(R u76 Z547 76),(R Z5627 u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u76 Z1445 76),(R Z6420 u104 104),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u49 Z2525 49),Z7549,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5823 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6580,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2782 u126 126),Z4212⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5266 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R Z6072 u104 104),Z1148,Z1148⟩,⟨Z2176,Z6965,Z2176,Z2176⟩,(R Z3049 u124 124)⟩,⟨⟨(R u8 Z367 8),(R Z5463 u127 127),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1342,Z6286,Z1342,Z1342⟩,⟨(R u45 Z2338 45),(R (R Z7403 u80 80) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3422⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5678 u126 126),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1496 93),Z6456,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2558 113),Z7730,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3688⟩,⟨⟨Z959,(R (R Z5852 u126 126) u127 127),Z959,Z959⟩,⟨(R u100 Z1800 100),(R Z6622 u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2817,(R Z4592 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4731 u126 126) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1000,(R Z5970 u80 80),Z1000,Z1000⟩,⟨Z1924,Z6684,Z1924,Z1924⟩,Z2856⟩,⟨⟨(R u8 Z261 8),(R Z5334 u84 84),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1192,Z6126,Z1192,Z1192⟩,⟨Z2236,(R (R Z7074 u80 80) u104 104),Z2236,Z2236⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z481 u12 12),(R Z5551 u103 103),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1381,(R Z6344 u80 80),Z1381,Z1381⟩,⟨Z2435,(R (R Z7462 u80 80) u104 104),Z2435,Z2435⟩,Z3506⟩,⟨⟨(R Z719 u80 80),(R (R Z5731 u103 103) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),(R Z6504 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2616 113),Z3794⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5143,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z6004,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1984,(R Z6781 u80 80),Z1984,Z1984⟩,(R u113 Z2928 113)⟩,⟨⟨Z300,(R Z5386 u84 84),Z300,Z300⟩,⟨(R u8 Z1220 8),Z6158,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u76 Z2281 76),(R Z7110 u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z512,(R Z5580 u127 127),Z512,Z512⟩,⟨Z1411,Z6389,Z1411,Z1411⟩,⟨(R u113 Z2507 113),(R Z7514 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3575⟩,⟨⟨(R u8 Z779 8),Z5798,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u64 Z1624 64),Z6548,(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2750,Z3877⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5229,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,Z6046,Z1128,Z1128⟩,⟨(R u45 Z2084 45),Z6887,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u8 Z355 8),(R (R Z5411 u84 84) u127 127),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1304,Z6224,Z1304,Z1304⟩,⟨(R u109 Z2323 109),(R Z7295 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3339⟩,⟨⟨Z555,(R Z5637 u127 127),Z555,Z555⟩,⟨(R u29 Z1477 29),Z6428,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2529 49),Z7567,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3639⟩,⟨⟨Z894,(R Z5828 u103 103),Z894,Z894⟩,⟨(R Z1733 u36 36),Z6588,(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R Z2786 u126 126),(R Z4277 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5287 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1161,Z6080,Z1161,Z1161⟩,⟨Z2184,Z6977,Z2184,Z2184⟩,(R u60 Z3055 60)⟩,⟨⟨(R u8 Z371 8),(R (R Z5486 u103 103) u126 126),(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1348,(R Z6302 u80 80),Z1348,Z1348⟩,⟨(R u109 Z2359 109),(R Z7409 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3454⟩,⟨⟨Z618,Z5688,Z618,Z618⟩,⟨(R u29 Z1501 29),(R Z6464 u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2578 49),(R Z7800 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3725⟩,⟨⟨Z980,(R Z5859 u127 127),Z980,Z980⟩,⟨(R u100 Z1848 100),Z6636,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2836 u103 103),(R Z4620 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5082 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1004,Z5980,Z1004,Z1004⟩,⟨Z1943,Z6696,Z1943,Z1943⟩,Z2867⟩,⟨⟨Z282,(R Z5354 u84 84),Z282,Z282⟩,⟨Z1198,Z6134,Z1198,Z1198⟩,⟨Z2240,Z7082,Z2240,Z2240⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z488 76),(R Z5561 u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1388,Z6354,Z1388,Z1388⟩,⟨Z2457,(R Z7477 u80 80),Z2457,Z2457⟩,Z3528⟩,⟨⟨Z724,(R Z5741 u126 126),Z724,Z724⟩,⟨(R u29 Z1566 29),Z6512,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u60 Z2637 60),Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5172,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z6012,Z1095,Z1095⟩,⟨Z1996,Z6794,Z1996,Z1996⟩,Z2946⟩,⟨⟨(R u8 Z310 8),(R (R Z5393 u84 84) u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1242,Z6184,Z1242,Z1242⟩,⟨(R u45 Z2304 45),(R Z7149 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨(R Z536 u12 12),Z5593,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u60 Z1417 60),Z6404,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2512 113),(R Z7531 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3593⟩,⟨⟨(R u8 Z791 8),Z5807,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1643,Z6558,Z1643,Z1643⟩,Z2757,Z3884⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5234 u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1135,Z6054,Z1135,Z1135⟩,⟨(R u109 Z2121 109),(R Z6932 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3005 60)⟩,⟨⟨(R u8 Z359 8),Z5425,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1327,Z6238,Z1327,Z1327⟩,⟨(R u109 Z2328 109),(R Z7312 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3359⟩,⟨⟨(R u76 Z594 76),(R Z5648 u126 126),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1487 93),Z6436,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2550 113),(R Z7597 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3645⟩,⟨⟨(R Z930 u84 84),(R (R Z5834 u103 103) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1749 100),(R Z6604 u104 104),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2796,(R Z4300 u84 84)⟩⟩,⟨⟨⟨Z141,Z5293,Z141,Z141⟩,⟨Z1172,Z6090,Z1172,Z1172⟩,⟨Z2188,Z7019,Z2188,Z2188⟩,(R u60 Z3060 60)⟩,⟨⟨(R u8 Z377 8),(R Z5498 u127 127),(R u8 Z377 8),(R u8 Z377 8)⟩,⟨Z1354,(R Z6316 u80 80),Z1354,Z1354⟩,⟨Z2382,(R (R Z7415 u80 80) u104 104),Z2382,Z2382⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5696 u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),Z6472,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2588 49),Z7835,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3738⟩,⟨⟨(R Z986 u84 84),(R (R Z5868 u126 126) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1858 100),Z6648,(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2840,(R (R Z4648 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5096,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1008,Z5988,Z1008,Z1008⟩,⟨Z1970,Z6718,Z1970,Z1970⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨Z292,(R (R Z5365 u84 84) u103 103),Z292,Z292⟩,⟨Z1203,Z6142,Z1203,Z1203⟩,⟨(R u60 Z2245 60),Z7086,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3237⟩,⟨⟨(R u76 Z497 76),Z5567,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1394,Z6366,Z1394,Z1394⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z7489,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,Z3536⟩,⟨⟨Z747,(R Z5748 u126 126),Z747,Z747⟩,⟨(R u93 Z1580 93),Z6524,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2676 u84 84) u124 124),Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5185 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,Z6020,Z1111,Z1111⟩,⟨(R u8 Z2034 8),Z6812,(R u8 Z2034 8),(R u8 Z2034 8)⟩,(R u60 Z2958 60)⟩,⟨⟨Z343,(R (R Z5401 u84 84) u126 126),Z343,Z343⟩,⟨Z1254,Z6200,Z1254,Z1254⟩,⟨(R u109 Z2315 109),(R Z7200 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3319⟩,⟨⟨(R u76 Z542 76),Z5603,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u60 Z1428 60),Z6412,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u113 Z2521 113),(R Z7542 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5813 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6570 u104 104),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2772,Z4124⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5252,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,Z6062,Z1140,Z1140⟩,⟨Z2151,(R Z6940 u80 80),Z2151,Z2151⟩,Z3018⟩,⟨⟨(R u8 Z363 8),Z5449,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1333,Z6266,Z1333,Z1333⟩,⟨(R u45 Z2334 45),(R Z7398 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3410⟩,⟨⟨(R u76 Z605 76),(R Z5661 u126 126),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1491 93),Z6444,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2554 113),(R Z7665 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3675⟩,⟨⟨Z934,(R Z5842 u127 127),Z934,Z934⟩,⟨Z1765,(R Z6612 u104 104),Z1765,Z1765⟩,Z2805,Z4396⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z5305 u126 126),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1179,Z6102,Z1179,Z1179⟩,⟨Z2199,(R Z7053 u80 80),Z2199,Z2199⟩,(R u64 (R u60 Z3064 60) 64)⟩,⟨⟨(R u65 Z440 65),(R Z5519 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,(R Z6326 u80 80),Z1359,Z1359⟩,⟨(R u45 Z2394 45),(R Z7431 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3467⟩,⟨⟨Z671,(R Z5703 u126 126),Z671,Z671⟩,⟨(R u29 Z1510 29),Z6480,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2602 113),Z3759⟩,⟨⟨Z992,Z5954,Z992,Z992⟩,⟨(R (R u100 Z1865 100) u104 104),Z6662,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,(R u64 Z2845 64),(R Z4701 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4707 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z997,Z5964,Z997,Z997⟩,⟨(R (R u100 Z1870 100) u104 104),Z6676,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,Z2852⟩,⟨⟨(R u65 Z232 65),(R Z5321 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,Z6120,Z1186,Z1186⟩,⟨Z2224,(R Z7070 u80 80),Z2224,Z2224⟩,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z476,(R Z5531 u127 127),Z476,Z476⟩,⟨Z1370,(R Z6341 u80 80),Z1370,Z1370⟩,⟨(R u109 Z2409 109),(R Z7451 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3498⟩,⟨⟨Z696,(R Z5727 u103 103),Z696,Z696⟩,⟨(R u93 Z1532 93),Z6496,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2613 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5110,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R Z5998 u104 104),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,Z6729,Z1975,Z1975⟩,Z2893⟩,⟨⟨(R Z297 u72 72),(R Z5383 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u8 Z1211 8),Z6153,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u76 Z2275 76),Z7092,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z502,(R Z5575 u126 126),Z502,Z502⟩,⟨Z1408,Z6378,Z1408,Z1408⟩,⟨(R u49 Z2497 49),Z7506,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3564⟩,⟨⟨(R Z771 u80 80),(R (R Z5794 u103 103) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),(R Z6540 u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2734,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5216,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,Z6034,Z1119,Z1119⟩,⟨(R u8 Z2046 8),Z6876,(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5407 u84 84) u127 127),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),Z6212,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2320 109),Z7285,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3333⟩,⟨⟨(R u76 Z548 76),Z5632,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u76 Z1451 76),Z6422,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u49 Z2526 49),Z7555,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5824 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6582,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2783,Z4229⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5267 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,Z6074,Z1154,Z1154⟩,⟨Z2177,Z6971,Z2177,Z2177⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u8 Z368 8),Z5475,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1344,(R Z6294 u80 80),Z1344,Z1344⟩,⟨(R u45 Z2339 45),(R Z7404 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3427⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z5681 u103 103),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1497 93),Z6458,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2575,Z7761,Z2575,Z2575⟩,Z3691⟩,⟨⟨Z960,(R Z5855 u126 126),Z960,Z960⟩,⟨(R Z1817 u103 103),(R Z6624 u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2820,Z4593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4732 u126 126) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1001,Z5974,Z1001,Z1001⟩,⟨Z1936,Z6690,Z1936,Z1936⟩,(R u64 Z2857 64)⟩,⟨⟨(R u8 Z262 8),(R Z5336 u84 84),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1193,Z6128,Z1193,Z1193⟩,⟨Z2237,(R Z7076 u80 80),Z2237,Z2237⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z483 u12 12),Z5555,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1382,Z6349,Z1382,Z1382⟩,⟨(R u64 Z2452 64),(R (R Z7466 u80 80) u104 104),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3508⟩,⟨⟨(R Z720 u80 80),Z5733,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),Z6506,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2617 113),Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5159,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z6006,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1987,(R (R Z6785 u80 80) u104 104),Z1987,Z1987⟩,(R u113 Z2933 113)⟩,⟨⟨(R u8 Z302 8),(R (R Z5388 u84 84) u126 126),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1229,Z6160,Z1229,Z1229⟩,⟨(R u100 (R u76 Z2283 76) 100),Z7115,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z531,(R Z5582 u126 126),Z531,Z531⟩,⟨Z1412,Z6390,Z1412,Z1412⟩,⟨(R u113 Z2508 113),Z7515,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3577⟩,⟨⟨Z781,(R Z5800 u126 126),Z781,Z781⟩,⟨(R u64 Z1625 64),Z6550,(R u64 Z1625 64),(R u64 Z1625 64)⟩,Z2754,Z3881⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5230,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1132,Z6049,Z1132,Z1132⟩,⟨(R u45 Z2090 45),Z6889,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u8 Z356 8),(R (R Z5413 u84 84) u126 126),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1307,Z6226,Z1307,Z1307⟩,⟨(R u109 Z2324 109),(R Z7298 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3351⟩,⟨⟨Z557,(R Z5641 u126 126),Z557,Z557⟩,⟨(R u29 Z1483 29),Z6430,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2530 49),Z7572,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3641⟩,⟨⟨Z906,(R (R Z5830 u103 103) u126 126),Z906,Z906⟩,⟨(R Z1734 u36 36),Z6592,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2787,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5288 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,Z6082,Z1167,Z1167⟩,⟨Z2185,Z6979,Z2185,Z2185⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨(R u8 Z372 8),Z5489,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1349,(R Z6304 u80 80),Z1349,Z1349⟩,⟨(R u109 Z2360 109),(R Z7411 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3455⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5691 u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),Z6466,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2579 49),(R Z7810 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3729⟩,⟨⟨(R Z983 u84 84),(R (R Z5862 u126 126) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1852 100),Z6638,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R (R Z2837 u103 103) u127 127),(R Z4625 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5083 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,Z5982,Z1005,Z1005⟩,⟨Z1948,Z6701,Z1948,Z1948⟩,Z2870⟩,⟨⟨Z283,(R Z5357 u84 84),Z283,Z283⟩,⟨Z1200,Z6136,Z1200,Z1200⟩,⟨Z2241,Z7083,Z2241,Z2241⟩,(R u64 Z3169 64)⟩,⟨⟨(R u76 Z489 76),(R Z5562 u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1390,Z6356,Z1390,Z1390⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7481 u80 80),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3530⟩,⟨⟨Z729,(R Z5742 u127 127),Z729,Z729⟩,⟨(R u29 Z1567 29),Z6516,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2651 u36 36),Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5179,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,Z6014,Z1102,Z1102⟩,⟨Z2001,(R Z6798 u104 104),Z2001,Z2001⟩,(R u60 Z2947 60)⟩,⟨⟨Z316,(R (R (R Z5395 u84 84) u103 103) u126 126),Z316,Z316⟩,⟨(R (R Z1248 u72 72) u84 84),Z6188,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u45 Z2312 45),Z7165,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨(R Z537 u12 12),(R Z5596 u126 126),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u60 Z1420 60),Z6406,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2513 113),(R Z7539 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3594⟩,⟨⟨(R u8 Z792 8),(R Z5809 u126 126),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R Z1653 u80 80),Z6560,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2763,Z3885⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5242,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1137,Z6056,Z1137,Z1137⟩,⟨(R u109 Z2122 109),(R Z6933 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3006 60)⟩,⟨⟨(R u8 Z360 8),Z5426,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1328,Z6246,Z1328,Z1328⟩,⟨(R u45 Z2331 45),Z7314,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3393⟩,⟨⟨(R u76 Z599 76),(R Z5649 u127 127),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1488 93),Z6438,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2551 113),Z7625,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3647⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5837 u103 103) u126 126) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1750 100),(R Z6606 u104 104),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2797,(R (R Z4308 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u8 Z147 8),Z5299,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1173,Z6092,Z1173,Z1173⟩,⟨Z2189,Z7029,Z2189,Z2189⟩,(R u60 Z3061 60)⟩,⟨⟨(R u1 Z408 1),(R Z5501 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R (R Z6318 u80 80) u104 104),Z1355,Z1355⟩,⟨(R u45 Z2383 45),(R Z7421 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5697 u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),Z6474,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2589 49),Z7844,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3739⟩,⟨⟨Z988,(R (R Z5871 u126 126) u127 127),Z988,Z988⟩,⟨(R u100 Z1859 100),Z6654,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2841,Z4649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5097,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1009,Z5990,Z1009,Z1009⟩,⟨(R Z1971 u104 104),Z6719,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z2889 u104 104)⟩,⟨⟨Z293,(R Z5368 u84 84),Z293,Z293⟩,⟨(R u8 Z1204 8),Z6146,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u60 Z2248 60),(R Z7087 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u76 Z498 76),Z5568,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1395,Z6368,Z1395,Z1395⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),(R Z7493 u104 104),(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩,Z3538⟩,⟨⟨Z748,(R Z5749 u127 127),Z748,Z748⟩,⟨(R u93 Z1581 93),Z6528,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2681,Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5186 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1113,Z6022,Z1113,Z1113⟩,⟨Z2038,(R Z6821 u104 104),Z2038,Z2038⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z347 u72 72),(R (R Z5402 u84 84) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1255 29),(R Z6202 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2316 109),Z7205,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3320⟩,⟨⟨(R u76 Z543 76),(R Z5606 u126 126),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u60 Z1431 60),Z6414,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2522,(R Z7543 u104 104),Z2522,Z2522⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5816 u126 126) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6572 u104 104),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z2773,Z4148⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5253,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,Z6064,Z1142,Z1142⟩,⟨Z2152,(R Z6943 u80 80),Z2152,Z2152⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u8 Z364 8),(R Z5452 u126 126),(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1335,Z6270,Z1335,Z1335⟩,⟨(R u45 Z2335 45),(R Z7400 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3412⟩,⟨⟨(R u76 Z606 76),(R Z5662 u127 127),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1492 93),Z6450,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2555 113),Z7680,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3677⟩,⟨⟨Z936,(R Z5845 u126 126),Z936,Z936⟩,⟨(R Z1787 u36 36),(R Z6614 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2807,Z4535⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z5306 u127 127),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1180,(R Z6110 u80 80),Z1180,Z1180⟩,⟨Z2205,Z7054,Z2205,Z2205⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨(R u65 Z452 65),(R Z5520 u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1360,(R Z6328 u80 80),Z1360,Z1360⟩,⟨(R u45 Z2395 45),(R Z7432 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3488⟩,⟨⟨Z682,(R Z5704 u127 127),Z682,Z682⟩,⟨(R u93 Z1527 93),Z6482,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2603 113),Z3763⟩,⟨⟨Z993,Z5956,Z993,Z993⟩,⟨(R (R u100 Z1866 100) u104 104),Z6664,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,Z2846,(R Z4702 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4708 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z998,Z5966,Z998,Z998⟩,⟨(R u45 Z1873 45),Z6680,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2853⟩,⟨⟨Z244,(R Z5322 u84 84),Z244,Z244⟩,⟨Z1187,Z6122,Z1187,Z1187⟩,⟨Z2225,(R Z7071 u80 80),Z2225,Z2225⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨Z478,Z5537,Z478,Z478⟩,⟨Z1374,(R Z6342 u80 80),Z1374,Z1374⟩,⟨(R u109 Z2412 109),(R Z7455 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3500⟩,⟨⟨Z714,(R Z5728 u103 103),Z714,Z714⟩,⟨(R u93 Z1534 93),Z6500,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2614 113),Z3774⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5122,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1056 29),(R Z6000 u104 104),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1976 u104 104),(R Z6733 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u49 Z2895 49)⟩,⟨⟨Z298,(R Z5384 u84 84),Z298,Z298⟩,⟨(R u8 Z1213 8),Z6154,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7093,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z504,(R Z5576 u127 127),Z504,Z504⟩,⟨Z1409,Z6382,Z1409,Z1409⟩,⟨(R u49 Z2505 49),Z7509,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3566⟩,⟨⟨(R Z773 u80 80),(R (R Z5795 u103 103) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,Z6544,Z1606,Z1606⟩,Z2736,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5217,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1122,Z6036,Z1122,Z1122⟩,⟨(R u8 Z2050 8),Z6881,(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R Z352 u103 103),(R Z5408 u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1292 93),Z6216,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2321 109),(R Z7293 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3335⟩,⟨⟨Z550,Z5633,Z550,Z550⟩,⟨(R (R Z1461 u84 84) u124 124),Z6424,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u49 Z2527 49),Z7559,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5826 u103 103) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6584,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2784 u126 126),Z4234⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5280,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1155,Z6076,Z1155,Z1155⟩,⟨Z2182,(R Z6974 u104 104),Z2182,Z2182⟩,(R u64 (R u60 Z3053 60) 64)⟩,⟨⟨(R u8 Z369 8),Z5476,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1346,(R Z6297 u80 80),Z1346,Z1346⟩,⟨(R u109 Z2356 109),(R Z7405 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3451⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z5683 u103 103),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1498 93),Z6460,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2576 49),Z7789,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3710⟩,⟨⟨Z962,(R Z5856 u127 127),Z962,Z962⟩,⟨(R u100 Z1846 100),Z6630,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R Z2834 u103 103) u127 127),Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5062,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,Z5977,Z1002,Z1002⟩,⟨Z1937,Z6692,Z1937,Z1937⟩,(R u64 Z2858 64)⟩,⟨⟨(R u8 Z263 8),(R Z5343 u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1195,Z6130,Z1195,Z1195⟩,⟨Z2238,(R Z7079 u80 80),Z2238,Z2238⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z485 u12 12),(R Z5559 u103 103),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1383,Z6350,Z1383,Z1383⟩,⟨Z2453,(R Z7471 u80 80),Z2453,Z2453⟩,Z3512⟩,⟨⟨(R Z721 u80 80),(R Z5736 u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),Z6508,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2626,Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5160,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z6008,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1989,(R Z6790 u80 80),Z1989,Z1989⟩,(R u113 Z2934 113)⟩,⟨⟨(R u8 Z308 8),(R (R Z5389 u84 84) u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1231,Z6178,Z1231,Z1231⟩,⟨(R u100 (R u76 Z2286 76) 100),Z7116,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨(R Z533 u12 12),(R Z5583 u127 127),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1413,Z6394,Z1413,Z1413⟩,⟨(R u113 Z2509 113),Z7516,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3589⟩,⟨⟨(R u8 Z785 8),Z5803,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1627,Z6552,Z1627,Z1627⟩,Z2755,Z3882⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5231,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1133,Z6050,Z1133,Z1133⟩,⟨(R u109 Z2115 109),(R Z6893 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u60 Z3000 60)⟩,⟨⟨(R u8 Z357 8),(R (R Z5414 u84 84) u127 127),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1317,Z6228,Z1317,Z1317⟩,⟨(R u109 Z2325 109),(R Z7305 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3352⟩,⟨⟨Z564,(R Z5645 u126 126),Z564,Z564⟩,⟨(R u93 Z1484 93),Z6432,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2532 49),Z7576,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3642⟩,⟨⟨Z907,(R (R Z5831 u103 103) u127 127),Z907,Z907⟩,⟨(R Z1735 u36 36),Z6596,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2791,(R Z4288 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5290 u103 103) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1169,Z6084,Z1169,Z1169⟩,⟨Z2186,Z6980,Z2186,Z2186⟩,(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨(R u8 Z373 8),Z5494,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1351,(R Z6306 u80 80),Z1351,Z1351⟩,⟨(R u109 Z2362 109),(R Z7412 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3456⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5693,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),Z6468,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2586 49),(R Z7815 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3735⟩,⟨⟨(R Z984 u84 84),(R Z5864 u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1853 100),Z6640,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R Z2838 u103 103) u127 127),(R Z4633 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5086 u84 84) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,Z5984,Z1006,Z1006⟩,⟨Z1960,Z6704,Z1960,Z1960⟩,Z2873⟩,⟨⟨Z290,(R Z5358 u84 84),Z290,Z290⟩,⟨Z1201,(R Z6138 u104 104),Z1201,Z1201⟩,⟨Z2242,Z7084,Z2242,Z2242⟩,Z3183⟩,⟨⟨Z491,(R (R Z5564 u103 103) u126 126),Z491,Z491⟩,⟨Z1391,Z6358,Z1391,Z1391⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7484 u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3531⟩,⟨⟨Z741,(R Z5745 u126 126),Z741,Z741⟩,⟨(R u29 Z1568 29),Z6518,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u100 Z2660 100),Z3818⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5181 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,Z6016,Z1107,Z1107⟩,⟨Z2032,Z6804,Z2032,Z2032⟩,(R u60 Z2950 60)⟩,⟨⟨Z320,(R (R (R Z5396 u84 84) u103 103) u127 127),Z320,Z320⟩,⟨(R (R Z1250 u72 72) u84 84),Z6192,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u109 Z2313 109),Z7170,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3317⟩,⟨⟨(R u76 Z539 76),(R Z5597 u127 127),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u60 Z1422 60),Z6408,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u113 Z2514 113),(R Z7540 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3595⟩,⟨⟨(R u8 Z797 8),(R Z5810 u127 127),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R Z1654 u128 128),Z6562,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2764,Z3886⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5245 u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1138,Z6058,Z1138,Z1138⟩,⟨Z2136,(R Z6934 u80 80),Z2136,Z2136⟩,(R u60 Z3009 60)⟩,⟨⟨(R u8 Z361 8),Z5438,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1329,Z6256,Z1329,Z1329⟩,⟨(R u45 Z2332 45),Z7390,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3395⟩,⟨⟨(R u76 Z600 76),(R (R Z5652 u126 126) u127 127),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1489 93),Z6440,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2552 113),Z7630,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3649⟩,⟨⟨(R Z932 u84 84),Z5839,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1751 100),(R Z6608 u104 104),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2802,(R (R Z4312 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u8 Z153 8),(R Z5301 u126 126),(R u8 Z153 8),(R u8 Z153 8)⟩,⟨Z1175,Z6094,Z1175,Z1175⟩,⟨Z2197,Z7034,Z2197,Z2197⟩,(R u60 Z3062 60)⟩,⟨⟨Z429,(R Z5502 u127 127),Z429,Z429⟩,⟨Z1356,(R Z6322 u80 80),Z1356,Z1356⟩,⟨(R u45 Z2386 45),(R Z7425 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3464⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5700 u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),Z6476,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2590 49),Z3741⟩,⟨⟨Z990,Z5883,Z990,Z990⟩,⟨(R u100 Z1860 100),Z6656,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2843,(R Z4668 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5100 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1010,Z5992,Z1010,Z1010⟩,⟨(R Z1972 u104 104),(R Z6723 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z2890 u104 104) u128 128)⟩,⟨⟨(R Z294 u72 72),(R (R Z5371 u84 84) u126 126),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1206,Z6148,Z1206,Z1206⟩,⟨(R (R Z2264 u12 12) u36 36),Z7088,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u76 Z499 76),(R Z5570 u126 126),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1396,(R Z6370 u104 104),Z1396,Z1396⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z7499,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩,Z3540⟩,⟨⟨Z750,(R (R Z5752 u126 126) u127 127),Z750,Z750⟩,⟨(R u93 Z1582 93),Z6534,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2682 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5192 u126 126) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z6024,Z1114,Z1114⟩,⟨(R u8 Z2039 8),Z6823,(R u8 Z2039 8),(R u8 Z2039 8)⟩,(R u60 Z2961 60)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z5403 u84 84),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1261 29),(R Z6204 u104 104),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2317 109),(R Z7207 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3323⟩,⟨⟨(R u76 Z544 76),(R Z5607 u127 127),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1440,Z6416,Z1440,Z1440⟩,⟨(R u49 Z2523 49),(R Z7544 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5817 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6576,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,Z2776,Z4165⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5256 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1143,Z6068,Z1143,Z1143⟩,⟨Z2156,(R Z6944 u80 80),Z2156,Z2156⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u8 Z365 8),Z5459,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1336,Z6272,Z1336,Z1336⟩,⟨(R u45 Z2336 45),(R Z7401 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3413⟩,⟨⟨(R u76 Z607 76),Z5674,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1494 93),Z6452,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2556 113),Z7685,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3682⟩,⟨⟨Z941,(R Z5848 u126 126),Z941,Z941⟩,⟨(R Z1788 u36 36),(R Z6616 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2808,(R Z4548 u126 126)⟩⟩,⟨⟨⟨Z194,(R Z5308 u126 126),Z194,Z194⟩,⟨Z1181,Z6114,Z1181,Z1181⟩,⟨Z2209,Z7066,Z2209,Z2209⟩,(R u60 Z3066 60)⟩,⟨⟨Z455,Z5526,Z455,Z455⟩,⟨Z1362,(R Z6330 u80 80),Z1362,Z1362⟩,⟨(R u45 Z2396 45),(R Z7435 u80 80),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3489⟩,⟨⟨Z692,(R (R Z5707 u126 126) u127 127),Z692,Z692⟩,⟨(R u93 Z1528 93),Z6484,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2604 113),Z3765⟩,⟨⟨Z994,Z5958,Z994,Z994⟩,⟨(R (R u100 Z1867 100) u104 104),Z6666,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,Z2847,(R Z4703 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22721 ok22721)
