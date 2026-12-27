import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s33191 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539285) (lf 155655) (lf 155655)) (node (lf 57728185999399) (lf 783712101364776988) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027415749) (lf 1008906378532094006) (lf 14027415749) (lf 14027415749)) (node (lf 15906726059) (lf 16846340214) (lf 15906726059) (lf 15906726059))) (node (node (lf 9740205152082650513412) (lf 878300893853155356) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176664260750) (lf 9150395795362336374814) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364932) (lf 139651399532616) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618513108) (lf 1044912086343680012) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161436819) (lf 900827139535339566) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542185) (lf 7822320299542938452008) (lf 35737953542185) (lf 35737953542185)) (node (lf 2072797) (lf 936833944040112140) (lf 2072797) (lf 2072797)) (node (lf 2072701) (lf 108861718052886) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 639043) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 819750794927980590) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 891803996086911014) (lf 7852564549) (lf 7852564549)) (node (lf 3277079) (lf 15838576696) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (node (lf 92919873962120) (lf 954848888547180572) (lf 92919873962120) (lf 92919873962120)) (node (lf 1062970472298791108) (lf 116560447045686) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 69826438291535) (lf 1152998479547695112) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11476787339) (lf 756694358199435294) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 10603839518) (lf 16308953267) (lf 16308953267)) (node (lf 118211661586583) (lf 1144052852273938510) (lf 118211661586583) (lf 118211661586583)) (node (lf 113039213253971786519593014) (lf 9076473702282449567758) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 12147925125) (lf 1135014320561684532) (lf 12147925125) (lf 12147925125)) (node (lf 1564851) (lf 7379481350381815316524) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 882790748645785614) (lf 15101321375) (lf 15101321375)) (node (lf 14093884496544902529086) (lf 140748494667812) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 352291) (lf 1144031966183538774) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 963865983540903982) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 1269816) (lf 7986815079) (lf 7986815079)) (node (lf 3260709) (lf 130855037943876) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3195253) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 9150593952646429409308) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 639040) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 91268592222216) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 878297596123529256) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 774711500119310376) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007711) (lf 139653010145376) (lf 1007711) (lf 1007711)) (node (lf 140204310192311) (lf 8707800029585975410702) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12282224791) (lf 1144014371850010678) (lf 12282224791) (lf 12282224791)) (node (lf 8389107765) (lf 9297978762848117375020) (lf 8389107765) (lf 8389107765)) (node (lf 17248821457) (lf 1130512368053829652) (lf 17248821457) (lf 17248821457)) (node (lf 141304359002337) (lf 936839987327336486) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 99517413499013) (lf 17047249022) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 7379517383576880857140) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 1071964473856475204) (lf 16577781959) (lf 16577781959)) (node (lf 3277113) (lf 1153055658313941062) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (node (lf 7449468971) (lf 6641602572536254922782) (lf 7449468971) (lf 7449468971)) (node (lf 16309215443) (lf 1135043453861691456) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028083) (lf 135249057988616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 783713206178758790) (lf 1144021519011135528) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418983) (lf 7379508369780556333096) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056395) (lf 1130512367248523272) (lf 2056395) (lf 2056395)) (node (lf 141303956300021) (lf 108861583835156) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10067542152) (lf 139648916504640) (lf 10067542152) (lf 10067542152)) (node (lf 4228309023) (lf 9298113870836938735660) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1130494776941264932) (lf 1892515) (lf 1892515)) (node (lf 3416479) (lf 134151559610406) (lf 3416479) (lf 3416479))) (node (node (lf 100617059360903) (lf 756690503600504860) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614601) (lf 1116991671688085556) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608430249) (lf 16846028880) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162439) (lf 134155988795496) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 9297942725255005323292) (lf 7046766629) (lf 7046766629)) (node (lf 13624713357) (lf 1144014369366474806) (lf 13624713357) (lf 13624713357)) (node (lf 1941613) (lf 1130537662727225452) (lf 1941613) (lf 1941613))) (node (node (lf 13490004101) (lf 85766403784732) (lf 13490004101) (lf 13490004101)) (node (lf 385065) (lf 100066161770526) (lf 385065) (lf 385065)) (node (lf 9003002017000365523092) (lf 14227767374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 114358605185036) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46731190509587) (lf 13087653934) (lf 46731190509587) (lf 46731190509587)) (node (lf 11511308765289750364200) (lf 9371846801737359360040) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6510338135) (lf 1130533258238197772) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050138345532) (lf 1153035863883120662) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10551960982613777399822) (lf 139651063988302) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1728707) (lf 9150404811357684154414) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 11141341222) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 2097208) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 127554691563656) (lf 1144000075715313692) (lf 127554691563656) (lf 127554691563656)) (node (lf 1062970471896088716) (lf 123157516910646) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 140203773485231) (lf 78074452492296) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155085) (lf 878301993499017246) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 9298113863140357341214) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 138552693194836) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775538359) (lf 747675607227482126) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 117110136348821) (lf 100066497511478) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466539) (lf 9150368781461153497132) (lf 1466539) (lf 1466539)) (node (lf 1144037465621446814) (lf 936833944174329870) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304358953199) (lf 127554355527716) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1400995) (lf 1117015865977405536) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 1144009971320078382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 138005084799032) (lf 7449927751) (lf 7449927751)) (node (lf 3211559) (lf 114362497499206) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3228023) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 139648446742556) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412361) (lf 1008922871206674496) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056519836713138) (lf 936823494652919816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154370575) (lf 878301994170105896) (lf 3154370575) (lf 3154370575)) (node (lf 846776247694688404) (lf 9150359772062875484200) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827037) (lf 139654889193596) (lf 1827037) (lf 1827037)) (node (lf 9372063017957968232630) (lf 127552879132686) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14429905047) (lf 116553870213155) (lf 14429905047) (lf 14429905047)) (node (lf 12685058221) (lf 11543248940) (lf 12685058221) (lf 12685058221)) (node (lf 942183) (lf 1130494776001740822) (lf 942183) (lf 942183)) (node (lf 141304291885304) (lf 107763280150566) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 8412526040113556504708) (lf 6198817663272125448220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 900818886352961588) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 140754334285892) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 134154378182736) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810471) (lf 94568603549726) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 963880277192065096) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 639588116658765836) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 122889) (lf 94568939372588) (lf 122889) (lf 122889)) (node (lf 855784546461073558) (lf 819747495453573160) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321749) (lf 1130531058946473992) (lf 6510321749) (lf 6510321749)) (node (lf 1153058410315284712) (lf 127553281785876) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1302683) (lf 1008916280780783688) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 9371909854331165917228) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 16845668388) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 1153055656166457382) (lf 3547567) (lf 3547567))) (node (node (lf 8486285992611741450374) (lf 9150341751067296202780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035209) (lf 9298113875234985246772) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 1071971070926241872) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342663) (lf 134156257230956) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 3825541129) (lf 819740898383806492) (lf 3825541129) (lf 3825541129)) (node (lf 14027366541) (lf 9150485880549023481910) (lf 14027366541) (lf 14027366541)) (node (lf 15906726061) (lf 140754334695542) (lf 15906726061) (lf 15906726061))) (node (node (lf 1138699) (lf 963877533110681628) (lf 1138699) (lf 1138699)) (node (lf 532521) (lf 963857187447767070) (lf 532521) (lf 532521)) (node (lf 65426781003799) (lf 14362001486) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511223) (lf 1153051256375050252) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10182981059645083369476) (lf 107214463942708) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516147) (lf 117659019165736) (lf 516147) (lf 516147)) (node (lf 6376054863) (lf 140754333827084) (lf 6376054863) (lf 6376054863)) (node (lf 141304224653501) (lf 134150485868566) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8191210140077751713934) (lf 14227767363) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 11677466670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 1071947981182058534) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 140753998102584) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3309933) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 1116978477548552220) (lf 11611234443) (lf 11611234443)) (node (lf 44535523106831) (lf 139650191573046) (lf 44535523106831) (lf 44535523106831)) (node (lf 131407344877742) (lf 82472499068936) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95118293049483) (lf 954852741804097566) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987297813) (lf 136350046027806) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108003719927611542) (lf 9372081013107238862932) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775440087) (lf 9076545759876487626766) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 47830836371463) (lf 963877534855512118) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056363) (lf 98967589650476) (lf 2056363) (lf 2056363)) (node (lf 193520556818524) (lf 1071941932995690510) (lf 193520556818524) (lf 193520556818524)) (node (lf 140204310388959) (lf 135250937036836) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88255274378863047984037892) (lf 16643981347) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007083520135) (lf 9371900848231422787630) (lf 127007083520135) (lf 127007083520135)) (node (lf 6912794663) (lf 891820488761327684) (lf 6912794663) (lf 6912794663)) (node (lf 3195179) (lf 9076734941847163109446) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 6346436652957855711262) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513262256791076936) (lf 1144030862041055296) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 68727597867093) (lf 107761266884616) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43433863667727) (lf 963877533915988008) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857884217955877012) (lf 783718699374067752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 1130481580922486792) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 17181032462) (lf 2039929) (lf 2039929))) (node (node (lf 100615985488007) (lf 117653516083264) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091053) (lf 109962706092076) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 10403102742) (lf 1892581) (lf 1892581)) (node (lf 141304157634784) (lf 114360350015526) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 88859811084653856798556166) (lf 711654507326717980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 12080119860) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 16845946950) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522881) (lf 8781713142954398154832) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 6715398556030482104350) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544308438262509879316) (lf 1144024264971239496) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028021) (lf 666609714423037964) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5435924489) (lf 954857684640227372) (lf 5435924489) (lf 5435924489)) (node (lf 1107989974220062870) (lf 100066832859176) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241820701) (lf 140747891343368) (lf 6241820701) (lf 6241820701)) (node (lf 140754200461544) (lf 1153055654958497812) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10478020865789331144716) (lf 1144024269602144328) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819226783) (lf 139649520484396) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1130533259848810532) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 936857579513495608) (lf 3293449) (lf 3293449))) (node (node (lf 2751782949) (lf 6641602571436743295004) (lf 2751782949) (lf 2751782949)) (node (lf 1044949476249747592) (lf 9150593965840568942644) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9150634525732254580904) (lf 140751448006736) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359055) (lf 17181818990) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 92919941079177) (lf 9150404801462079504412) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906611397) (lf 1116992771199713334) (lf 15906611397) (lf 15906611397)) (node (lf 16980484269) (lf 630578718380752904) (lf 16980484269) (lf 16980484269))) (node (node (lf 5033517067) (lf 13087506460) (lf 5033517067) (lf 5033517067)) (node (lf 12282405043) (lf 1144001175226941470) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 16912449614) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826975260727) (lf 81373390077966) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117110136283283) (lf 12080930868) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548467) (lf 138549740404776) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 747682759824424974) (lf 6375989279) (lf 6375989279)) (node (lf 9445872513899808129212) (lf 91270471270436) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1843357) (lf 14362001475) (lf 1843357) (lf 1843357)) (node (lf 13490495621) (lf 900815588220796974) (lf 13490495621) (lf 13490495621)) (node (lf 15369543845) (lf 140754334040102) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 9002947964452679057476) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 15771984011) (lf 9298113862040845713436) (lf 15771984011) (lf 15771984011)) (node (lf 61028197556239) (lf 1117002666804314176) (lf 61028197556239) (lf 61028197556239)) (node (lf 1990771) (lf 1153011673687425032) (lf 1990771) (lf 1990771))) (node (node (lf 10537246853) (lf 10603749406) (lf 10537246853) (lf 10537246853)) (node (lf 93091568025196665124454420) (lf 6420241649148895789096) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 761939) (lf 138552827412566) (lf 761939) (lf 761939)) (node (lf 140204310421687) (lf 107761669537806) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10671546515) (lf 13087719478) (lf 10671546515) (lf 10671546515)) (node (lf 4362575917) (lf 7822239236948668891180) (lf 4362575917) (lf 4362575917)) (node (lf 15101321425) (lf 140747891392526) (lf 15101321425) (lf 15101321425)) (node (lf 9445881521099733975230) (lf 1153055656032239652) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905692598437) (lf 16912769148) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035937878814244998) (lf 138550143057966) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 13154607172) (lf 15638257831) (lf 15638257831)) (node (lf 3424565) (lf 130855172161606) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674252) (lf 92369580261406) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 1117015860944044096) (lf 5839167571) (lf 5839167571)) (node (lf 68727329300533) (lf 8707800026287440527368) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 86871016292486) (lf 11274838056) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424767508519) (lf 9297942731852075089960) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 1130494775062216712) (lf 1826971) (lf 1826971)) (node (lf 66528306077753) (lf 91269397528596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7896026205551422750854) (lf 548928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 1135001672419491884) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 1130537656955863062) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 1153035864956862502) (lf 3260675) (lf 3260675))) (node (node (lf 96218610196615) (lf 9150296715071022415900) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455614661) (lf 9150485879449511854132) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196222757367775272) (lf 1130537660177088582) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3227973) (lf 1153055658985029712) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 878294296783290396) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 9150368773764572102686) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704470319253) (lf 9150548940839411433544) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 1153011673955860492) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1204243) (lf 11543273516) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 11274813480) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980386013) (lf 137998104985612) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 1153012774138593302) (lf 2072827) (lf 2072827))) (node (node (lf 85837127663780156267462668) (lf 117653516173379) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1597507) (lf 810743595673223214) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 140754334023716) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 1062963868517138488) (lf 3195157) (lf 3195157))) (node (node (lf 3825541159) (lf 94568469331996) (lf 3825541159) (lf 3825541159)) (node (lf 12175328513094792527882) (lf 9372080995515052818484) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742795) (lf 16846258284) (lf 7315742795) (lf 7315742795)) (node (lf 3342673) (lf 1153055660595642472) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 57727112241161) (lf 7822203199355556839452) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906513099) (lf 12214337590) (lf 15906513099) (lf 15906513099)) (node (lf 16040943819) (lf 2097307) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342520455) (lf 819744752848519196) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664227982) (lf 9297969747952281223198) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990909030104334484) (lf 9298276015816687157320) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618513076) (lf 107761535320076) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7748434236364146507923) (lf 954870335063883822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 7896107275837910876200) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810589) (lf 10403020812) (lf 1810589) (lf 1810589)) (node (lf 14020088513050675347548) (lf 1153030366324899862) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551816850382935736334) (lf 1597518) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1614019) (lf 7822239238048180518958) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1130512369261789222) (lf 7852564517) (lf 7852564517)) (node (lf 3293463) (lf 15972810808) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554691580068) (lf 10469507100) (lf 127554691580068) (lf 127554691580068)) (node (lf 990906280788394124) (lf 9298113876334496874550) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 69826438094895) (lf 6051171642093026263048) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13624270987) (lf 878294296917508126) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 1144001175227056158) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164759) (lf 123159530176596) (lf 135804116164759) (lf 135804116164759)) (node (lf 113038991888536552793096246) (lf 6125057700878335901710) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14295408773) (lf 1144021519816441908) (lf 14295408773) (lf 14295408773)) (node (lf 1564843) (lf 783720898397323308) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 1130511268139532302) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902398014) (lf 107763145932836) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 417827) (lf 15033720928) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 11677581358) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 2056248) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 134153572876356) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3277173) (lf 10000375941) (lf 10000375941)) (node (lf 3020201997) (lf 9371954881531346681884) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929432590) (lf 136347495546944) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 8560036922513145774088) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080497675) (lf 810740302842593320) (lf 2080497675) (lf 2080497675)) (node (lf 134702859460773) (lf 7822194198753371848744) (lf 134702859460773) (lf 134702859460773)) (node (lf 778267) (lf 9298276029010826690656) (lf 778267) (lf 778267)) (node (lf 135805189939383) (lf 8781587005880947834894) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14429708439) (lf 1144021519950659638) (lf 14429708439) (lf 14429708439)) (node (lf 4094009373) (lf 9371765739143089799212) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942032) (lf 16845537300) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358969569) (lf 11140530214) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 125906229502117) (lf 1135043458626453624) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 819754093462863924) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1130534361507938372) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 127557308317776) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (node (lf 3154436111) (lf 774706001621647390) (lf 3154436111) (lf 3154436111)) (node (lf 14430134419) (lf 1144050653250650176) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320661) (lf 17180983304) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1006739465) (lf 783720904101576748) (lf 1006739465) (lf 1006739465)) (node (lf 135801968418967) (lf 810740297138339880) (lf 135801968418967) (lf 135801968418967)) (node (lf 1663131) (lf 936833943771676680) (lf 1663131) (lf 1663131)) (node (lf 136905775554793) (lf 114359142055956) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 237595) (lf 139651063988288) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 9371900847131911159852) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 90170355810340) (lf 1990891) (lf 1990891)) (node (lf 3449251) (lf 17181229094) (lf 3449251) (lf 3449251))) (node (node (lf 127005875364007) (lf 756690504540028956) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 1135006070466002996) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 1044949473161969744) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211591) (lf 135255500439656) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 9371729701549977747484) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906463885) (lf 900819986267308086) (lf 15906463885) (lf 15906463885)) (node (lf 1639370194860933164) (lf 140754334613612) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 110512261111941) (lf 900827138327379996) (lf 110512261111941) (lf 110512261111941)) (node (lf 532527) (lf 9150404802561591132190) (lf 532527) (lf 532527)) (node (lf 1098999269653250196) (lf 1117009263874179150) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040562678857908) (lf 9076734909961325903884) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 29139004465157) (lf 1116999921649516590) (lf 29139004465157) (lf 29139004465157)) (node (lf 11511308769138242388008) (lf 11274928168) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6510338127) (lf 1130537656284774412) (lf 6510338127) (lf 6510338127)) (node (lf 114852565098911132447113276) (lf 127553416003606) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10671546511) (lf 963886881576763476) (lf 10671546511) (lf 10671546511)) (node (lf 1613893) (lf 9297978763947629002798) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 16845684774) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 140753058463800) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 109961632350236) (lf 1400875) (lf 1400875)) (node (lf 1062970472298741900) (lf 9150593966940080570422) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 140203773452463) (lf 8559928836122088685576) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1946263563) (lf 89620801388574) (lf 1946263563) (lf 1946263563)) (node (lf 31339638464533) (lf 117658348077086) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951430) (lf 139652204838996) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204444672231) (lf 7674593210272011567118) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 117110136283269) (lf 100060793167926) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466523) (lf 9297942734051098345516) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 1130517865209397262) (lf 1843297) (lf 1843297)) (node (lf 141304358953151) (lf 129753378816036) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1466531) (lf 1135030262339436640) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 116559910174766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 135250333057080) (lf 7449927719) (lf 7449927719)) (node (lf 3260711) (lf 8707800060372300988486) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 9298275991627431346204) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465225) (lf 14227767360) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 9127264264) (lf 2007157) (lf 2007157))) (node (node (lf 5301854223) (lf 92369916002344) (lf 5301854223) (lf 5301854223)) (node (lf 1098981675319574692) (lf 9297933724652820332584) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810643) (lf 138004547862555) (lf 1810643) (lf 1810643)) (node (lf 9150697582724241866934) (lf 130851414065166) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100615985488019) (lf 116559171977280) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058205) (lf 1116987273641459756) (lf 12685058205) (lf 12685058205)) (node (lf 843811) (lf 137998776074262) (lf 843811) (lf 843811)) (node (lf 1157564759124410592) (lf 7674737338654227218470) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1368103) (lf 6420178592157042720796) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 98961281515572) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 936857584546742342) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408193) (lf 135253889826896) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 9297933719155262193694) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158293) (lf 13422411848) (lf 64327135158293) (lf 64327135158293)) (node (lf 134706483601589) (lf 7674485122781442850828) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5435940873) (lf 94563235029036) (lf 5435940873) (lf 5435940873)) (node (lf 1107989974220161190) (lf 7379517376979811090472) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389402717) (lf 1130533257969762312) (lf 8389402717) (lf 8389402717)) (node (lf 140754200477940) (lf 130851816718356) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1269907) (lf 13422362691) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 123156845821996) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 1044925283906158628) (lf 1990819) (lf 1990819)) (node (lf 3383707) (lf 1153056755678101542) (lf 3383707) (lf 3383707))) (node (node (lf 8486322021408760414342) (lf 9297915703657241051164) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249747652) (lf 9371900851529957670964) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117020816129425608) (lf 1130534362313244752) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457353) (lf 135255768875116) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 7822239228152575868956) (lf 7046897705) (lf 7046897705)) (node (lf 15906611409) (lf 9371846809433940754486) (lf 15906611409) (lf 15906611409)) (node (lf 16980484325) (lf 5239505895649074839560) (lf 16980484325) (lf 16980484325))) (node (node (lf 1006739467) (lf 1008913529384468508) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 10603724830) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 1144031961552699470) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440279127) (lf 1153055654421626892) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 12147925139) (lf 963877534721294388) (lf 12147925139) (lf 12147925139)) (node (lf 1007679) (lf 9150548923247225389096) (lf 1007679) (lf 1007679)) (node (lf 8523604055) (lf 698139315632504846) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345131228) (lf 135249997512726) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302685) (lf 14228676692) (lf 1302685) (lf 1302685)) (node (lf 11953940565910645915652) (lf 1116988373153087534) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 1130534359494672422) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 108864805060676) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3211631) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 1134992876326469660) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806735) (lf 9298276005921082507318) (lf 61028331806735) (lf 61028331806735)) (node (lf 139654017663150) (lf 6125057697579801018376) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10537246859) (lf 963859941058854942) (lf 10537246859) (lf 10537246859)) (node (lf 93089501971846011145191444) (lf 138549069316126) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553853078) (lf 123159664394326) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775440055) (lf 9529917454) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 47832447049751) (lf 1008913531129298998) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056347) (lf 9371756731943835041836) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 1130534357884059662) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204310388927) (lf 17181212708) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88255274414891845003001860) (lf 16644333688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044231) (lf 117659421818926) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 1130512371275055172) (lf 16040927463) (lf 16040927463)) (node (lf 3244331) (lf 1153035867104346182) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 846771849111306380) (lf 6641584558137745408030) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206729) (lf 14362001472) (lf 15101206729) (lf 15101206729)) (node (lf 68727597867061) (lf 108860778528776) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96217938911371) (lf 1008913530189774888) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675319459988) (lf 7822203205952626606120) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827027) (lf 1130485978969063432) (lf 1827027) (lf 1827027)) (node (lf 66528440393833) (lf 1153056754067488782) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 118208171532423) (lf 123158389325888) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091037) (lf 954857684640317484) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 16845553686) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 8560226090190170095654) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120682653817520134) (lf 711654508266242076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 1144013269854847028) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004648) (lf 1130531063107223622) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3547567) (lf 9003074071839315427408) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 13086867491) (lf 13355835527) (lf 13355835527)) (node (lf 105015105872015) (lf 7379481342685233922078) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726246480931749908) (lf 116561655005256) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641205973) (lf 1153003977374351372) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 663565) (lf 954870334929666092) (lf 663565) (lf 663565)) (node (lf 9076653868811560468630) (lf 9150404808059149271080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 140754333794312) (lf 8389369885) (lf 8389369885)) (node (lf 2056315) (lf 90170020102166) (lf 2056315) (lf 2056315))) (node (node (lf 10478164980977407000588) (lf 116559171977294) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325167) (lf 9298276000423524368428) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1071946881670430756) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 13288128568) (lf 3326217) (lf 3326217))) (node (node (lf 31338833174565) (lf 6715389547731715719196) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044949476249731208) (lf 136351522422836) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1117020816129196200) (lf 15570526312) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3457359) (lf 135256305746036) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 128104447402149) (lf 9297978754052024352796) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832672909) (lf 1135007169977630774) (lf 14832672909) (lf 14832672909)) (node (lf 1135037413930598572) (lf 7674476113383164837896) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9597722763) (lf 1116999920441557020) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 900806792127774750) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248573974) (lf 17046683726) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 69826975162455) (lf 6124994650483552600078) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10537312389) (lf 12080144436) (lf 10537312389) (lf 10537312389)) (node (lf 1548459) (lf 139649252048936) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 1130494775464869902) (lf 8523603999) (lf 8523603999)) (node (lf 9335178535360133824700) (lf 8560036937906308562980) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15033680028) (lf 14362894422) (lf 15033680028) (lf 15033680028)) (node (lf 117111478853765) (lf 109962840309806) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 138001863180344) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178789) (lf 1153035866970128452) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 9371900838335818137628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197523471) (lf 1135017065582231616) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986913395) (lf 747672308692598792) (lf 7986913395) (lf 7986913395))) (node (node (lf 11610988677) (lf 13087522846) (lf 11610988677) (lf 11610988677)) (node (lf 99517816152213) (lf 6641602578033813061672) (lf 99517816152213) (lf 99517816152213)) (node (lf 761931) (lf 139652339056726) (lf 761931) (lf 761931)) (node (lf 135805995245751) (lf 108861181181966) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12282159251) (lf 1116999922186387510) (lf 12282159251) (lf 12282159251)) (node (lf 4362575901) (lf 7896026213243641315372) (lf 4362575901) (lf 4362575901)) (node (lf 17248821471) (lf 140754333843470) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099197104318) (lf 1153056755543883812) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99517145063557) (lf 16912449603) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 139649654702126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 16845930564) (lf 16577847527) (lf 16577847527)) (node (lf 3424567) (lf 134153707094086) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1543626759) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 9150341752166807830558) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 16643981376) (lf 14430150867) (lf 14430150867)) (node (lf 68727329169461) (lf 9076734907762302648328) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95667109314694) (lf 13087604776) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424767508503) (lf 9371729708147047514152) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 85221278416904) (lf 1728715) (lf 1728715)) (node (lf 1693419988264583272) (lf 936830091722686484) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237141) (lf 1597504) (lf 1237141) (lf 1237141)) (node (lf 4362592303) (lf 1144008871808450604) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 1107970730551590934) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 127554489745446) (lf 3293443) (lf 3293443))) (node (node (lf 127005338443943) (lf 9297870667660967264284) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595147973) (lf 9298059832039456702516) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757233557544) (lf 1130538759688732742) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3260741) (lf 1153056758496673872) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 774708756574732316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855780147877691534) (lf 810734798640676894) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206597) (lf 123158724870216) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461493) (lf 1153012773467504652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675923) (lf 13087637548) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558569) (lf 1116985074618204200) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810645) (lf 882790748511567884) (lf 1810645) (lf 1810645)) (node (lf 2089211) (lf 10066788374) (lf 2089211) (lf 2089211))) (node (node (lf 10537312397) (lf 117660831105102) (lf 10537312397) (lf 10537312397)) (node (lf 565315) (lf 7822230230848925761582) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 137999849816102) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 1098992666072973368) (lf 3277077) (lf 3277077))) (node (node (lf 2751782921) (lf 9150359765465805717532) (lf 2751782921) (lf 2751782921)) (node (lf 1925323) (lf 900819985864589366) (lf 1925323) (lf 1925323)) (node (lf 7449960523) (lf 16846274670) (lf 7449960523) (lf 7449960523)) (node (lf 3375445) (lf 1153056760107286632) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 95667980976156) (lf 3825541157) (lf 3825541157)) (node (lf 14027415693) (lf 1116992771199598646) (lf 14027415693) (lf 14027415693)) (node (lf 16040943787) (lf 2097403) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490004103) (lf 878301993364799516) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 819741997895434270) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364884) (lf 9372062992111659581512) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618382004) (lf 108861046964236) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1220629) (lf 11678277678) (lf 1220629) (lf 1220629)) (node (lf 66524816023593) (lf 109962437656616) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353181) (lf 16845471756) (lf 16980353181) (lf 16980353181)) (node (lf 14020088513050675347516) (lf 114359276273686) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551960965571011592206) (lf 136352529055822) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 7896026214343152943150) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 936839992360697894) (lf 6778560549) (lf 6778560549)) (node (lf 3326231) (lf 16375513144) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 1044928033423917192) (lf 1116978477548437532) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062963874826322060) (lf 9371900852629469298742) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13503584176538450182190) (lf 6124958618387998687240) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 13624500363) (lf 774708756708950046) (lf 13624500363) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 116558836432926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804653068487) (lf 9150593983432754987092) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672243) (lf 90169483231246) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14295670933) (lf 100066497396790) (lf 14295670933) (lf 14295670933)) (node (lf 1564827) (lf 7822203208151649861676) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 891797947900542990) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544365527102) (lf 108862657576996) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1351843) (lf 15033172035) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 1116988373153202222) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 138004279394360) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 135253084520516) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3162487) (lf 11074117765) (lf 11074117765)) (node (lf 7315234853) (lf 136349911810076) (lf 7315234853) (lf 7315234853)) (node (lf 100949364644899552838074382) (lf 138546787237952) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880243) (lf 1153012773199069192) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 878300894658461736) (lf 5301723147) (lf 5301723147)) (node (lf 134702859460757) (lf 7895981175048344272936) (lf 134702859460757) (lf 134702859460757)) (node (lf 680011) (lf 138555109113976) (lf 680011) (lf 680011)) (node (lf 9372063017957968363734) (lf 9076734911060837531662) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12282159239) (lf 10939383872) (lf 12282159239) (lf 12282159239)) (node (lf 8389107757) (lf 94563235004460) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 1130537656821645332) (lf 843877) (lf 843877)) (node (lf 141304224751841) (lf 1044926379994841126) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8412490009117514285188) (lf 1144050657881211000) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 8264961099116549947444) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1130538759554515012) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 129756331606096) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 7449468967) (lf 774706002561171486) (lf 7449468967) (lf 7449468967)) (node (lf 16309182611) (lf 1144052852273938496) (lf 16309182611) (lf 16309182611)) (node (lf 136905641320629) (lf 1153049057083326472) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 122893) (lf 819749701120606252) (lf 122893) (lf 122893)) (node (lf 135802505322663) (lf 98967321215016) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956932425629850) (lf 10402988040) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956300009) (lf 9002947938064399990804) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 253979) (lf 954873085252239432) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 117659287601196) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 137999715598372) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 1153049059096592422) (lf 3482023) (lf 3482023))) (node (node (lf 127005338427527) (lf 7822176177757792567324) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912455598217) (lf 1144013269854961716) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899561) (lf 1130531063778312272) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260743) (lf 17181769832) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 810733699129049116) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832771269) (lf 7896107283534492270646) (lf 14832771269) (lf 14832771269)) (node (lf 16980484331) (lf 1130538762373087342) (lf 16980484331) (lf 16980484331))) (node (node (lf 13490266249) (lf 85767142006812) (lf 13490266249) (lf 13490266249)) (node (lf 368681) (lf 86866653610014) (lf 368681) (lf 368681)) (node (lf 1761367) (lf 1135023662652096590) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1153035863212032012) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 1144021519413788718) (lf 46732801187861) (lf 46732801187861)) (node (lf 516157) (lf 116559507521576) (lf 516157) (lf 516157)) (node (lf 8523620447) (lf 1130538755796418572) (lf 8523620447) (lf 8523620447)) (node (lf 141304224719085) (lf 129752439291926) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12819095695) (lf 1008922877850550356) (lf 12819095695) (lf 12819095695)) (node (lf 46734143692805) (lf 9371765740242601426990) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241445) (lf 1130531060959739942) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 140753326932024) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 954848888547295260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806795) (lf 136351656640566) (lf 61028331806795) (lf 61028331806795)) (node (lf 139654017663206) (lf 1152999579059339272) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1946263557) (lf 900827138461597726) (lf 1946263557) (lf 1946263557)) (node (lf 64325255864357) (lf 9371909846634584522782) (lf 64325255864357) (lf 64325255864357)) (node (lf 999917328870719638) (lf 9298276022413756923988) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204444672215) (lf 91268994875406) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7822230220957683957892) (lf 954863187500105782) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056371) (lf 810742495222071340) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 10403037198) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358887647) (lf 130852890460196) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1351717) (lf 1135030264486920288) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 9150539919346505515054) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 138005219033144) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 8781587036667273412678) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3277175) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 9372062967922403770396) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223439) (lf 1117009263874179136) (lf 6510223439) (lf 6510223439)) (node (lf 68727329415253) (lf 1044909887320424456) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5301985295) (lf 107213658521640) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675319574676) (lf 9371720700947792756776) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810635) (lf 698134917183275016) (lf 1810635) (lf 1810635)) (node (lf 9372063017957162926262) (lf 134149948997646) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118208171532435) (lf 116553870237760) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091061) (lf 1135001672419377196) (lf 16980091061) (lf 16980091061)) (node (lf 942187) (lf 891797948437413910) (lf 942187) (lf 942187)) (node (lf 141304291885280) (lf 108862791794726) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 88858040197222780681601030) (lf 6641539521041959993372) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874309) (lf 954862082686713908) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731139051561) (lf 1130517868967493702) (lf 57731139051561) (lf 57731139051561)) (node (lf 3440961) (lf 17181573200) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 9371720695450234617886) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 1117002666804363336) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 78074720927756) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 663567) (lf 107213927071788) (lf 663567) (lf 663567)) (node (lf 1107989974220161174) (lf 819747496393097256) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321693) (lf 1130534357481406472) (lf 6510321693) (lf 6510321693)) (node (lf 136905708437736) (lf 134150351650836) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1269899) (lf 13423370312) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 136350985551916) (lf 12819292319) (lf 12819292319)) (node (lf 1597603) (lf 1044925281758674980) (lf 1597603) (lf 1597603)) (node (lf 3178761) (lf 936856480001851448) (lf 3178761) (lf 3178761))) (node (node (lf 8486322024707295297670) (lf 9371702679952213475356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936859236700815496) (lf 117659824472116) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1117020816129425576) (lf 1130537660848177232) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3293515) (lf 17181802604) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 7046766601) (lf 8264961085922410414108) (lf 7046766601) (lf 7046766601)) (node (lf 14832771213) (lf 954863182198456374) (lf 14832771213) (lf 14832771213)) (node (lf 139104127590573) (lf 6051162634893771505672) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5033271307) (lf 10940022812) (lf 5033271307) (lf 5033271307)) (node (lf 3691421747) (lf 1116979577060065310) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672326) (lf 15033172046) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440148023) (lf 1153056753933271052) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295408787) (lf 1008913530995081268) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558540946620442) (lf 123156577386536) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 1130485979371716622) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345131196) (lf 17181098006) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15100797085) (lf 1144030866671910996) (lf 15100797085) (lf 15100797085)) (node (lf 14295834821) (lf 1135002771931004974) (lf 14295834821) (lf 14295834821)) (node (lf 16443547845) (lf 1130537658029604902) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 114362363281476) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 116558702215196) (lf 11745452171) (lf 11745452171)) (node (lf 61028197556295) (lf 9372080996614564446262) (lf 61028197556295) (lf 61028197556295)) (node (lf 139654017630382) (lf 90169080578056) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11610988683) (lf 1008913529518686238) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593337380) (lf 139648580960286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 9150593984532266614870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775308983) (lf 1071934784022183950) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10256632915856606773254) (lf 12215148598) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224227824150015983770) (lf 819749694476828716) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818512) (lf 1130537656418992142) (lf 193520556818512) (lf 193520556818512)) (node (lf 9445881521099734106334) (lf 1153049058962374692) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517413531813) (lf 16643981379) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575462789314) (lf 123156980039726) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 936856485035114564) (lf 16577798375) (lf 16577798375)) (node (lf 3195187) (lf 127556637229126) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674276) (lf 6715371534432717832222) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15034097864) (lf 1117010363385823296) (lf 15034097864) (lf 15034097864)) (node (lf 66528305913909) (lf 114358336749576) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 96217938911367) (lf 11274616867) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 95668786282536) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 738675560167014408) (lf 1827019) (lf 1827019)) (node (lf 66528440393785) (lf 82473304375316) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 118209782210711) (lf 524323) (lf 118209782210711) (lf 118209782210711)) (node (lf 1135011022027194524) (lf 11543363628) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1990885) (lf 1130531059885998102) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 8707800042780114944038) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952352403462) (lf 7822131141761518780444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101424440460528091144) (lf 7822320306140008218676) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13282128667113555558440) (lf 1071965573368102982) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178821) (lf 1153051260938453072) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 734173611149213724) (lf 11208417415) (lf 11208417415)) (node (lf 131404458746023) (lf 783713201815928862) (lf 131404458746023) (lf 131404458746023)) (node (lf 134704470319301) (lf 9298113886230101524552) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641205941) (lf 738667308461096972) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 663561) (lf 11543085091) (lf 663561) (lf 663561)) (node (lf 35737953558581) (lf 9371765736944066543656) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305045) (lf 698136016963354636) (lf 15101305045) (lf 15101305045)) (node (lf 1024123) (lf 9076536757075279380502) (lf 1024123) (lf 1024123))) (node (node (lf 10478164998020038606868) (lf 116553870327875) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325151) (lf 9372062976718496792620) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 1130537657895387172) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 13959299128) (lf 3408145) (lf 3408145))) (node (node (lf 22542605918217) (lf 774704902110019612) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 138550545711156) (lf 1663051) (lf 1663051)) (node (lf 1117020815994978472) (lf 16846225512) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3539279) (lf 17181868148) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 9371765730346996776988) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906414733) (lf 1144014369366589494) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 76974940848136) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 1135014318951071772) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 109961766567966) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038389123694614) (lf 1135043453861691470) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975162423) (lf 675618013189423118) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12147990677) (lf 13087703092) (lf 12147990677) (lf 12147990677)) (node (lf 1548443) (lf 9372062974519473537064) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 85221681070094) (lf 15101321431) (lf 15101321431)) (node (lf 2089087) (lf 1153012775078117412) (lf 2089087) (lf 2089087))) (node (node (lf 303139) (lf 1117010368419266646) (lf 303139) (lf 303139)) (node (lf 15369674949) (lf 9150485876150976970798) (lf 15369674949) (lf 15369674949)) (node (lf 1892455) (lf 138001997414456) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 127556503011396) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 117658213859356) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 1144024264971190336) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 7231871349203642138632) (lf 16577896691) (lf 16577896691))) (node (node (lf 11611119757) (lf 1144003926154002462) (lf 11611119757) (lf 11611119757)) (node (lf 134702322573477) (lf 6715389554328785485864) (lf 134702322573477) (lf 134702322573477)) (node (lf 778323) (lf 136354475212896) (lf 778323) (lf 778323)) (node (lf 140204310323415) (lf 1153030365788028942) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14429642899) (lf 1135007169977540662) (lf 14429642899) (lf 14429642899)) (node (lf 8389140541) (lf 100067101294636) (lf 8389140541) (lf 8389140541)) (node (lf 15101305041) (lf 1130493676355878932) (lf 15101305041) (lf 15101305041)) (node (lf 9408965512754617893054) (lf 882796790993584166) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229469349) (lf 16913031292) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575395639430) (lf 9298276001523035996206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1044942876092203076) (lf 16040911047) (lf 16040911047)) (node (lf 3178809) (lf 135253218738246) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763625100) (lf 9371702681051725103134) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309199059) (lf 16912449600) (lf 16309199059) (lf 16309199059)) (node (lf 112434676557187077582389300) (lf 1153035862943596552) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 95668115988618) (lf 1116999921246863400) (lf 95668115988618) (lf 95668115988618)) (node (lf 65424633159703) (lf 6715425583125804515368) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 137997836550152) (lf 2056403) (lf 2056403)) (node (lf 1693419988264583224) (lf 9932570644) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1237129) (lf 138546787123235) (lf 1237129) (lf 1237129)) (node (lf 4362592287) (lf 116559775957036) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 1130538756467507222) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 129753513033766) (lf 3326211) (lf 3326211))) (node (node (lf 100616656707719) (lf 6346436651858344083484) (lf 100616656707719) (lf 100616656707719)) (node (lf 110514274869385) (lf 954862082686828596) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 140754334302278) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293509) (lf 129757942218856) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 774704902311346204) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260774) (lf 7822230222052832739358) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330671253) (lf 136352864600136) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664330421) (lf 936825693676175372) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013707411) (lf 878301994572759086) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 1134999473396121640) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353237) (lf 1130511268005314572) (lf 16980353237) (lf 16980353237)) (node (lf 2056435) (lf 107762206408726) (lf 2056435) (lf 2056435))) (node (node (lf 103914386137229) (lf 123158389325902) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 98967723868206) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 882796796832153638) (lf 7315693637) (lf 7315693637)) (node (lf 3162391) (lf 140751447654456) (lf 3162391) (lf 3162391))) (node (node (lf 7046766631) (lf 9371720694350722990108) (lf 7046766631) (lf 7046766631)) (node (lf 1663115) (lf 100060793143350) (lf 1663115) (lf 1663115)) (node (lf 16040960235) (lf 16846323828) (lf 16040960235) (lf 16040960235)) (node (lf 3391829) (lf 1153055660864077932) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 2751766537) (lf 9150368772665060474908) (lf 2751766537) (lf 2751766537)) (node (lf 15906463941) (lf 1135007169977516086) (lf 15906463941) (lf 15906463941)) (node (lf 9224444023324234301610) (lf 1130534363923857512) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11342520453) (lf 89620667170844) (lf 11342520453) (lf 11342520453)) (node (lf 385069) (lf 819741998834958366) (lf 385069) (lf 385069)) (node (lf 1098995421161226388) (lf 9372081006510169096264) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9150688575524852891828) (lf 1153030365653811212) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 29139004465171) (lf 11677491246) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511056563710617616424) (lf 9298059825442386935848) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1826911) (lf 1130531059214909452) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 9076734915458884042774) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551960982613777399830) (lf 138546787237955) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 100067235512366) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1130517866820010022) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 16509747256) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3228009) (lf 872488965) (lf 872488965)) (node (lf 127554691580040) (lf 1134992876326354972) (lf 127554691580040) (lf 127554691580040)) (node (lf 1062970472298791052) (lf 117659958689846) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 13503516619794991923246) (lf 7674485120582419595272) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7453250302387237781643) (lf 819744752982736926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 9150539910550412492830) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 136353669906516) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775538391) (lf 8560027918612425900046) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 99516339626117) (lf 900827140072210486) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056383) (lf 95669054717996) (lf 2056383) (lf 2056383)) (node (lf 17114587295) (lf 1130512367651176462) (lf 17114587295) (lf 17114587295)) (node (lf 115457101795695841518534718) (lf 114360215797796) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368227) (lf 15033983072) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 1135002771931119662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986864231) (lf 138004682096696) (lf 7986864231) (lf 7986864231)) (node (lf 3162407) (lf 17181474884) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3211639) (lf 13221601413) (lf 13221601413)) (node (lf 7315234829) (lf 138548935098396) (lf 7315234829) (lf 7315234829)) (node (lf 1712209) (lf 139646433083456) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 882780298319167496) (lf 16309182643) (lf 16309182643))) (node (node (lf 2080497671) (lf 819747502097350696) (lf 2080497671) (lf 2080497671)) (node (lf 134702322458773) (lf 94569274638376) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 139654620758136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372063017957968363702) (lf 1153035863346249742) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14429642887) (lf 5235040320) (lf 14429642887) (lf 14429642887)) (node (lf 8389107741) (lf 954857684640202796) (lf 8389107741) (lf 8389107741)) (node (lf 827427) (lf 1130538756333289492) (lf 827427) (lf 827427)) (node (lf 1157564759124410592) (lf 140748628885542) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 8412526037914533249156) (lf 1144052856904466556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874311) (lf 100067638165556) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 140750642962500) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 130855843250256) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 7449468943) (lf 7822194193255813709854) (lf 7449468943) (lf 7449468943)) (node (lf 8929188018558074372242) (lf 954873077803106376) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 1153056753664835592) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5435940877) (lf 94568939257900) (lf 5435940877) (lf 5435940877)) (node (lf 135801968320663) (lf 9150395800859894513704) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 16845438984) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 1153035863748902932) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286299) (lf 963880284506996808) (lf 1286299) (lf 1286299)) (node (lf 8523341871) (lf 9150548925446248644652) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 11007123492) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 1153051258119880742) (lf 3514795) (lf 3514795))) (node (node (lf 6715398561535624495238) (lf 92369446043676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128106595131529) (lf 116560312827956) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 1130533262801600592) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293511) (lf 130857722298476) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 98966515908636) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906513093) (lf 109963377180726) (lf 15906513093) (lf 15906513093)) (node (lf 139104127639725) (lf 140754334629998) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 900812293645844612) (lf 954870333855924252) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 532525) (lf 954849988058808350) (lf 532525) (lf 532525)) (node (lf 65426781003847) (lf 1144030862041055310) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511255) (lf 17181016076) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10182836931262867980292) (lf 900827139937992756) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1007677) (lf 9298113868637915480104) (lf 1007677) (lf 1007677)) (node (lf 6510338079) (lf 140747891376140) (lf 6510338079) (lf 6510338079)) (node (lf 141304224719037) (lf 130851950936086) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14966579343) (lf 14228414548) (lf 14966579343) (lf 14966579343)) (node (lf 11953940559313576148996) (lf 954858784151830574) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443613413) (lf 1130533259983028262) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 140753863868472) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 10469621788) (lf 11745468587) (lf 11745468587)) (node (lf 61028331806791) (lf 138550679928886) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144045712696983726) (lf 6124994647185017716744) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3020136461) (lf 107212987547678) (lf 3020136461) (lf 3020136461)) (node (lf 64325255864341) (lf 123155906297886) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 9372062998708729348180) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672183) (lf 8560036925811680657422) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1237015) (lf 954870335600754742) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 810742496161595436) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348688) (lf 1130531059349127182) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358887615) (lf 134151425392676) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88255274414894044227608610) (lf 1144037463741677664) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 118210990497927) (lf 9298113871936450363438) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 17181925432) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 9002947965552190685254) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7231862348606289805445) (lf 3342711) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 9372080982320913285148) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223433) (lf 1135023662652096576) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415221) (lf 140746615619592) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 43432789794823) (lf 954870334661230632) (lf 43432789794823) (lf 43432789794823)) (node (lf 1098977826827436180) (lf 6715398561528040243240) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056413) (lf 698136016694919176) (lf 2056413) (lf 2056413)) (node (lf 9372058511608756486326) (lf 135249460641806) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782145171) (lf 117658683621440) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992669) (lf 1144008871808335916) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 1130512368188047382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304291852512) (lf 1153030367398641702) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 88859811120685952419553314) (lf 6715326497336932417564) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120437257) (lf 1008905279020466228) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 13288824902) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506497) (lf 1153049061915164752) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971431) (lf 6641611579735509680158) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509879364) (lf 1135017065582280776) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104933028053) (lf 1152999579327774732) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 106505) (lf 954857689941966892) (lf 106505) (lf 106505)) (node (lf 1107986125593821334) (lf 7896026211044618059816) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369941) (lf 1130538755527983112) (lf 8389369941) (lf 8389369941)) (node (lf 140754200477928) (lf 17181081620) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1286173) (lf 1135017070347386952) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 138550008840236) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 1130531060825522212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 13153894456) (lf 3211529) (lf 3211529))) (node (node (lf 1384489) (lf 6420241642551826022428) (lf 1384489) (lf 1384489)) (node (lf 1044945627757707400) (lf 123157382692916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1049465172316979368) (lf 140751447654427) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342667) (lf 135255903092846) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 100066027552796) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906513037) (lf 12214452278) (lf 15906513037) (lf 15906513037)) (node (lf 15906676909) (lf 6124949611188743929864) (lf 15906676909) (lf 15906676909))) (node (node (lf 5033287691) (lf 10469531676) (lf 5033287691) (lf 5033287691)) (node (lf 92487031301390908245950482) (lf 1134993975837982750) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12617996332616565440534) (lf 16643981390) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 69826975260759) (lf 666610813934665742) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99516339626131) (lf 12080021539) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 136350717116456) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 738675560569667598) (lf 8523604047) (lf 8523604047)) (node (lf 9445872513900345000124) (lf 747687701855387684) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1843359) (lf 14362001443) (lf 1843359) (lf 1843359)) (node (lf 15369576645) (lf 1144009971319963694) (lf 15369576645) (lf 15369576645)) (node (lf 16443547813) (lf 1130538757541249062) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 8707800059272789360708) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3260783) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 9150539909450900865052) (lf 15772016811) (lf 15772016811)) (node (lf 43435743043599) (lf 13422362688) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144045712696983726) (lf 8560027915313891016712) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95118293049477) (lf 10940039198) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337364) (lf 9298275992726942973982) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778333) (lf 136353804124246) (lf 778333) (lf 778333)) (node (lf 140204310421719) (lf 1107963581578018830) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10256777044238822162438) (lf 12214362166) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 819749695416352812) (lf 4362575925) (lf 4362575925)) (node (lf 193520556802128) (lf 1130538755930636302) (lf 193520556802128) (lf 193520556802128)) (node (lf 9445881521099734106302) (lf 1153051257985663012) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 95119098552453) (lf 16644595832) (lf 95119098552453) (lf 95119098552453)) (node (lf 963880284776317062) (lf 136351119769646) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 1130517868833275972) (lf 15638257863) (lf 15638257863)) (node (lf 3391797) (lf 129755660517446) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 1062944631225090188) (lf 756691603112132638) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 15033172032) (lf 1728595) (lf 1728595)) (node (lf 68727329300565) (lf 8560226073697495678984) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 783713206178758790) (lf 11275624488) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 9150368779262130241576) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 1130493675550572552) (lf 2056415) (lf 2056415)) (node (lf 66528440295481) (lf 90169885884436) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 118209782145159) (lf 1335360) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564735) (lf 1116987273641574444) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1130534358420930582) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 8781587019075087368230) (lf 3219847) (lf 3219847))) (node (node (lf 100617059377319) (lf 86871887822876) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101532530700077006856) (lf 109963242962996) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 108807751456828358694338600) (lf 1130534361642156102) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195205) (lf 1153052360450097232) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 878288799225069596) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 95668115193886) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 117661166649416) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641074869) (lf 8560027917512914272268) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1225023080049508360) (lf 11544059948) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 31339772813353) (lf 1008898681950699560) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843421) (lf 1130493675819008012) (lf 1843421) (lf 1843421)) (node (lf 1040507) (lf 91269531746326) (lf 1040507) (lf 1040507))) (node (node (lf 10478164998020038606860) (lf 116561319460942) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702584) (lf 9372080991117006307372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 1130538757407031332) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 1044949469739221048) (lf 3457297) (lf 3457297))) (node (node (lf 57727112241189) (lf 7822194192156302082076) (lf 57727112241189) (lf 57727112241189)) (node (lf 7181295691) (lf 139650057355316) (lf 7181295691) (lf 7181295691)) (node (lf 7449976939) (lf 15838961772) (lf 7449976939) (lf 7449976939)) (node (lf 3244369) (lf 17181884534) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335443) (lf 3228003) (lf 1335443) (lf 1335443)) (node (lf 128104447385737) (lf 900805692213428252) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906611341) (lf 8265096208204882935862) (lf 15906611341) (lf 15906611341)) (node (lf 69826438324303) (lf 8559919828922833928200) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13624254603) (lf 1144021518205829148) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 9298059819944828796958) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 1144050653250650190) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 82472901722126) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295474325) (lf 1135006070465912884) (lf 14295474325) (lf 14295474325)) (node (lf 2056381) (lf 6715398563727063498796) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 137998239203342) (lf 17114603743) (lf 17114603743)) (node (lf 69826975227999) (lf 11006312484) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 319523) (lf 1135024762163740739) (lf 319523) (lf 319523)) (node (lf 14295801989) (lf 9298059828740921819182) (lf 14295801989) (lf 14295801989)) (node (lf 7449944167) (lf 138002668585016) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 129755526299716) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 3020251173) (lf 123155772080156) (lf 3020251173) (lf 3020251173)) (node (lf 100949364581849158054887438) (lf 116553870327872) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16443662547) (lf 7674593206973476683784) (lf 16443662547) (lf 16443662547))) (node (node (lf 774704907278172292) (lf 774711505823563816) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322573461) (lf 774711499179786280) (lf 134702322573461) (lf 134702322573461)) (node (lf 778315) (lf 138553498501216) (lf 778315) (lf 778315)) (node (lf 140204310323383) (lf 114358739402766) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10671546503) (lf 1135014320695902262) (lf 10671546503) (lf 10671546503)) (node (lf 4094074909) (lf 9150404810258172526636) (lf 4094074909) (lf 4094074909)) (node (lf 17248821469) (lf 137998641856532) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002361) (lf 891803990382542886) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125905424130181) (lf 17046683715) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 9372080992216517935150) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1130531062973005892) (lf 16040911015) (lf 16040911015)) (node (lf 3211577) (lf 17181491270) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 6420241643651337650206) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 17046683712) (lf 14295916691) (lf 14295916691)) (node (lf 112434528969722038816768052) (lf 127552476479496) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 95668115988614) (lf 1135014319756378152) (lf 95668115988614) (lf 95668115988614)) (node (lf 93696104730989123407855654) (lf 810740296198815784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728667) (lf 1130511267736879112) (lf 1728667) (lf 1728667)) (node (lf 1693419988130267192) (lf 107762072190996) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1220745) (lf 138546787147840) (lf 1220745) (lf 1220745)) (node (lf 8523358271) (lf 9150539918246993887276) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 140754333909014) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 130853024677926) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 6715371533333206204444) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035271) (lf 12080234548) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915945) (lf 13959913552) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342661) (lf 130857453863016) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4899282953) (lf 878297595318222876) (lf 4899282953) (lf 4899282953)) (node (lf 1071952929991475342) (lf 98966650126366) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470204565) (lf 138551887888456) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 9395699724) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12013723795) (lf 95668450885678) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 1144006672785080360) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832803997) (lf 1130512367516958732) (lf 14832803997) (lf 14832803997)) (node (lf 2056427) (lf 7674737329858134196246) (lf 2056427) (lf 2056427))) (node (node (lf 8117414155484147122316) (lf 639011) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 819750793988456494) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1130511269750145062) (lf 7315693605) (lf 7315693605)) (node (lf 3211543) (lf 15570108472) (lf 3211543) (lf 3211543))) (node (node (lf 31338833174537) (lf 6715398554930970476572) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772246155) (lf 954863182198341686) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 16510050422) (lf 15906726091) (lf 15906726091)) (node (lf 3424597) (lf 1153056760912593012) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p33191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45de2dc85eca2eb1a942b7517385c20b9419a517187b617ba8b7c7c7109d07ae0d381ea908b2154422516d8fce189c405883aa2d7067c02b910b8b5e442a8b4c3db0bd5459e1bd802d072145962fe8630a2c716cc31851618c7a1c34340515f8f121e4a8aec237066905f60be812ca2b7067c2d782dd03a545660cf85b103a514be42e880f0a5d455e0258160a2ab18ec351482b90561eba89cc2d70db20abc3d39138a2a7202c3d6515189aa10828a7c26503a1453630d85630d0143d636386290add12ce1c283dd21e912c625884d30965424603c9090a297116c25751498c7a16542b7514786f6018c1e184932282450e8a181368fa30e0c3e8514585ba44e2415c7c71056174a8a1c7810fc945062d68493075144fe414877181020bc6405877085df0bbc19082f0a1cb0674872513d8d020a743425139833e44e289dc19f05b208040e988650bb144e62d2806103a50ed61c283b4a26f067c07d82d703a644d609b91338f561e0641c878085a701cc1dc42cf85a60c64167506f80f241ba898c1430a4a12ba345c11f09fe1212342c68b0aaa1a12897c45309ee10aa896c5a30bad44ae2cc81c888ef11dc2725129813602fa893c63d0d05449631e85950d05045e1c185990392045c0598022a2470dac17451218ad6008a88fd11b1f8544762c890588363067401882490361446e7e486d91ee9446609482cc8d9b18f434346c98d92157436641ed8b8607b288bc0db0462026c12d47bb90a61eea88ac5bb0e521b1a889c6c70d8a0b9c256511188ba1922420c8571081443e04d80d8a21b06a41188022a2170b640e95109802a15ba883c5b1074f0df41d34ff39fe61b647c3510586fa01941d448439072210a881c2990669440636a8f7ea1ff069c2df856ea1fb17540e888658c66208a3fdc86510ce1fea87dc013217135166d482ab1a8943e623790f790be1ffe42987fea1eb01041d050f38ade1bf432184e490b716cc2f6476190b61d844078530a1e30cec1bb485190be1b743b1c76310a10e3e1bd838e8fc321543f050ef833a06c2382c6f50e0943b613d8630a1d716cc2f550e78dfa439a874c631045e0cd2873c63f09c943961558579006a06ca3d3c3090f4e21543de50e38cfa1c5a870c1430a4a064286fc52706ea1cea86ec4fb072a108a86dc6fb0a461b0439c50d982ca0d940688188a1af19e4333856ea1ab205440b87cea1a71be427e866f0e35126624c88050f291c662808718a1a31be438b87190c7a163c2b747578032004c29280d88eab00143ab8754877b01dc1de50cf8df61a9439c84d30c91433629987252197402440643bd870a12a42e083bca1930dcc39e50c78b1a086c2f750c58b3e1762861c579036111ee23a847b09c94306295819aa17f14e422a50bd8b7207aa85dc0a104da035a85cc01901b142de1508334a16b13ec21350b38cee1bb2858c29905d542be3ce87bea15b3b3c76486d71d651cf637d873c8f8320e43e050ab870606940268022a153116c27250a787b61e92852d0a30bad1de642b87789a6334cc69884e4a1471e7441247dd90161f723cec8570f3942860c580dca13f0f7c3d2c5b721351d7e3af87a4814f05b4053509d814603621dbc385076d426e1c283b8a13316f42e2827ca1230e148485097857a165c3208688a11706dc0114791a1161e42436c43d0eca1e5a3b5c76b0f211c0e37a87028fe721b43f950958bfa18b2849c6fb03da16fc2e1873ca12317141dc508f8b8607aa846c1a703d9422e433880ca11304540918022a10f158c3415085845e0a02841c4fb09051fc628584ed087a1dac3f85081870a0ef283fc3850b8a0ef283ec1a70b8a07b283dc4f708a6108a83cc8670fe11dee41c877a905f212c41750778c7a1a0283ac4f7084541ce27c834d20e31be438c47d790ae1f5a837c5c503d541b6406880390ce200a835c789101d1d963b287f28ed71dac4068532a0d3404c40748058ec62012830d0611531419e3ee880b0f4541962808428a0c71ee4429878aa0c3064c51447378df61cda82fc7d710ae209282ec16902da036282dc65306821c1a82cc5fd0c35415e117827ca0ab16d42f55053845e185c0dc82548beb154436345f38be615442fa50518aba158c316504f8aa2154c316504d8ece2182825c0a90c124112824d00910b140e619f9038a08f06a40d58334a08b08bc12c50438f4e21543ea5041851e2d4281fc3fd09c940f637c83510c321c6a80dc6f5203540ee033808f0012036281cc6f509e6194c38350238dea13cc3298359204540de80e8376a06b1f2c3c4c85d0f1140ce1a4822f036a40c420b8254a06306d41a482528f6f21743db502f870e0e24272502d88b211c2815c459093140a605d81c104b5409e082864b0909409614c9020a0470ddc80e8706a04308bc1a48334a03f058c2798174a03b404c3e5501b89e61c1a3e8c595074118d63cd863390aa1e9a06fc6330ab618d206ec0dd0022037a3b4c7690fa1206e37b85170e491d4e3a9881b0a9d21b641f886ca0330dcc3a4501788b6121280ac1bb0449404e42e885aa023019c06c500f8f9240364338790a01721bc3ccc8170f3140264338864a00f02a412c5005869209523c6c86510ce1f223b3c7670f19400e2858532a003058c276833b02e914de0b2850f06ba061a29ac3fb084112de29b84b70a69) (ReplayFast.packedGroup 6 0x48ae14f82eca45316e42c6922783d607a40e39025038948962cc81c6a4470c8c12c522180820f94047521f8b3207121dcc06d0771487603683e3011d486e3bd87a0a43301041f3808e95df0bbc16b8aee8857150422a4425884a133421550938b620194132842f2125423613b85bf2119485e13b908ea3cb479477952158d9e484e2328645020504d607d8134a42319842b7520f8a621ecc407520d85320b22905c5c303d1482611b856ea40f040c011520583f2202287ec5bb21f9480e827885aa403161c2f651ff86de0cd28fed0510d9d47ee27c8712a3f315cc2e851f78b7a42028c5c061231547d60b7819aa3e7131c3c351f189ea120a1d3c05d074d47be27b84208233046408151ed8aea1b642eb51eb8b020e428f4c1d322a60ea28f3c26303a147962498f30a3c73a940768f2697432e840998b80a3c30874035808ea3bf16d437191a4a3bb069c2df81eb00461ed614f81028bb7120c26d84228bb31ed43ec45458bb615142ec4f1b9e363c7a8edc47f0fa1476603683b6909b1b5c42643bb80da0eea8ebc15f090947562d985eea3a716d42f751d18d961b141b691cf8a4e06428dec0fb107146761fe80a69deb0b5c16c8ef4a2ff161c2f7516180ba098c2d281d0a29315dc2ea47f98f5e1fe28a0d15322b1424e8499106a27715d436c85daa2270dac17551018b6617cc2f78743209d0e9e1d385b104c6424a87ed0510d8943d682790eaa1c716cc84a50c39e4a0f1c79450938fd21ebc0e84f1b842607e478d508f8b7e07a282dcf2507823c8a433c77b000920762fb881c906b20d431343bb8b6e0eea42ec4ed0a61215e2dd90f490a7170c889484d8b4a44ea08bc1a5022d212e2d290fc908f15cc8de483f8b4a423a41cc065108d207e0d390928a8f01842a348178706452240ac06522fd202e1be9140901301948ce48078da644023fbc19d21851fbe37c90e282eb058c0ba418382ca060a0c4c16503111c2e37a870a835f06740d741b3833a06ca0bbc16302ed05e60b1817882e3058c0b8417382c605ca1c9c37b0725061e0b28186830b05940c241d5833e07520e6c19f03990ea61be83a883a3067c0e841cf833e073a390c6f70e411c9e37b87268e471bdc39147ed8dea416a383c6f50e0d0eae1be83aa8e131bd438447258dee1c923e9c6e122c11e3e3e9878e8f8f205c40a475d8f8e1d723b9c7c70ee51ec640587b08eb7202c3ad47e790161f9a3c1c80b0f051fae41f87ea8eef20fc3bb47b990a61ee23d9c85d0f650c5642e8314898f219c26347c590722132116c84b04591ed642587f6852f215c14b475990ae1d622a7c81f0a9d131e40384c68f67202426343f98fde0fe23d8c7ed07f10c563e28314852f1ed414b422d8f6608b23acc7b1045900163ac80048eb71d6c002475d8eba00128a6c70d0b1e45321d3c5b100ca10c41d351a18b7a0ed202fc05f23414566032915885a70e14169512b834a44aa888c6fd222106c62bf81b0a20f019488350e182d2438238cc6f90e31436628c90d8a1cb083487250c78b72431a85dc0712175040e0b581028c931bf4324423b835208ea39ac6fb0e691ce637d87388e771bec39d41e9834e07a20bfc16702fd07260d281c8838f06940e341c5834a07120f3c1a703cd181e37f86068e2f1be438b47158df21c52389c6f90e250eee1c283ba854b06ac15244678712119a0c8c16903211c6e37c871aa0370d1c80d42e780ea0b9a254c5c10951436e1b790daa1bf1bec86f507d80f241f281ec50120794736194832305d5472e13b80dea393116c25551c78272008a8e2c74f0cde1d3212ec7790221095e12b831b04b9470e1ee909aa38301b484d50fd83fa43f28dfc5bd213540961b5902481af062c06b47af8f8e1eba8dec2130ba9462e100918aa3770ff421347858c76124c16e8784a1fb067c13290fc90cb21942ea514781f6451a8b7c523219144e610091388f0b04dc351916f0f09423e10086d7221621942eb42e7834e0b9c84751b98efa208a3fec85d0ff946de016808088fb06040cd447788fa11da8dac19f04d607421c8c37b0721074e0cf81d2a317067c2d2918aa3670d3419a41ed80ea069c17381eca2c3163c8b0514f833e453a8d8c073210146be2bb859f0ba914be29787fca35b17f4394862ca0ff01e483f517b894a45ea410c7af0a9e1f1c41044a9870a01dc25483baa26f018489b51ab89f61212866c50d2199000e2d38002905b215c4164835909620d289ac2470afa4622427c05901f6211e16e8493226a456240ec6270f5e1f1c41e47c390ce1f0c18a40038bee1a8c423884f10ae1f1c40e87850a9e000c09b51a98bca15ba8b4c5b722d1469e1a482d0a34b18f436251a3855e11b408851a18b5210ec1d3519f8ac618c28cec2d722b1466e03085af226d0ee61c285b707c60ee2837c1a720dd42f635a82ee8917069c85e4487890e132c24551998d6a12c21d0c3830741465e2a98630a32b16d42f6519389b613542555191865209ea8c7c31b04f546362aa86c490ab04dc3ea877d90aa1df22a3c5470a8a462e16b81d28d4318ec350510b833e442a8c4c5f70c15461e07d8136a30b062c06c518388c612ba8c0c55f0ac2008a8bfc37d05ba45048ac9153a2a61f9a8bec18b221d1dbe3b780808837106c20484e4a2d3162c8b4517b893e13928bcc18f01b1)) (q (ReplayFast.packedGroup 6 0x15dc82f534f882e10746da4d7389b20c9419584df0c921c3439c4d638aee0e3a02fcd1700be35ca66acdf703de33549b48cdb808a4e6a66ad34f1ac6336c66a539b8b2609440e2534f9b424e6c03581ef270608149a78d66a73707e46c45399800e00ec9c14ba184d610ec5d08a74a69f09449a753978b7618c29b2c47f26c9486e2c182b124354e5601d808ea72705ac0b681a700f2008a9c8c255271f138c0b384d102da02fc0238420a49b146c0c44d5b9bd2453c6c24d0189e60d1c3844cf582661a7c6ad4ce3a01e0dda667c07924993336279870881e303c466680e301ce338a666cccd01d63402078cccf19ea03c4694538d82ce05a40cd51ada35a43429c5c265170d219e17481f905ae2b3a088c86702214e262de9164a70f103c12c536b8d5a12aa9b4cd0326d24e0c033936aa70b16c489b536ba6d6340a9c1cd0301ca41746965381895e47629bfcdb91be60f0c6e7534f807e4d3a9bec1490d6a0bb28b1c5fd22c54dee0b5816d070601040114cfb865e0c9467d5379844217ba9bbc1a704414dd66dc83cf1bbd4dce10d85eca6e3150c0cd53518292058267dc27d26a1009e013802d19f5421e843861a9ac7081c1088d62a6df36e41e28dcea6db0f446dc536b81ca34b29b4c0ef19c94d9e2dd91aca4d308249345365858e04b29b1c5fd21fd4d861c1838507dd44860b5816d0ad244829afc1ff010146060b5816d23014d7616c8adca6b716e42f8535982da05a4070c27701c120c641887dd071d336e1028cdaa6af036414053558a1e4c62484c26512114d4e9a9826704c636429a9c4e309b2134426f8d1904ca34c29a8c16d02d203829a7c16b02da4d3a876c32f064a43b29a7c1c5034a155c011534d86ba0dda9a5d05d04f54d262e482268fdf13f41a687eea68f171403c926ea68b04940b0534387120e1425653418b22163c240533f89d640dc38447cd8a4a1ad40aa84ae8f771eec3e6533d8dfe4cee30184e482a705340a98022a673143437b816309da1eca99bc23505014cd61c1838708414cce334867b0add4cc6286928b219614c2997c55d0aa21a1a996c3f307da16dc840532b89da4c52945c363251541ae276931520d614c2994c44d0a164c9e2769315264b41ac2995323819611340c493218f2212da98fc17f23b6109298ec0b902fd4c6e26d84d5095d4c660c493178f2214c298ac343015e05da989c3750e9d4c4622a842483bb0774177530f86a61c5a975c50525d54c3608e82cea617165c0e4530983b20882983c1dd04414c161b982838d5a148c39c427f85060c8c13f530388b2131a979c1d705dd2f6636092f297834c0c5ec82fd17814c0e18182f518214c0608f8482a5ff075c8e6827ca0571a3c81552fd8a3e1d0c97dc3730e754be6329865518e94bde2318102a5eb132c25752f382920bb2978c3690a361c92959c10525654a4636e92910e454bbe18d83170632075c13e872905d54bb62cb85930e354a2e286928aa5d70d4c83852e98e8a19c438b52e78a3e1cf2972c1e122454b8e1af92c18a264b02970c35f0e454b7e4319296a5bb0d0432d87068ff7116434784710ff61c8a964c4f906a2147c3a0836f20e21ce439d860f25914a2628a83690d1e4a2494b52db845e0dcc14052d9a42e0bba96bc5b90bd54b5614c82cca5a716441d052d1890a4b3e26d8426a59b0d443a284f90e2d4b2e0928484a59316ec86852c7a0121c92962c45f02054b0e3c78800a5831a3c39152bf8b26071a95ec34709e6182438452bb823a0b3295cc70d04a94ade0da82caa56b116c25652b38c960b32958c07100452f56328865317a94abe3e3852ca3fb16ec8fe52ad86d21c8c955d00b03114aa62dd86c4a54f17041da52a58152182412c52a38c461c92950c6910d3e32da3f9d0130fd9110639287f308814a7e1948254a53b116c240529b8152095a94cc4ef0ca21c1a94bc65120354a568248706a5271b74948c76310d5126e1d2849aa51f1a7c391528d86c64a2e348872282f304340bc5289a0921c8a943d04f23a94a162e091c0a507075c13d40d181a22b52940c077076d1dde3bb8796a4ff163493ec03f03894916102924487770f8c1dd51718b1645c2857d259055a42ba93dc5b103a146ce3438681053246ca93cc0fd05494236038908ca4ef147c39c527580e646fa8f5c46d23d547a624682d523d1485e0389216a33f15748cf5273808a0712931c59924c549c632082a482fb010c0be526f8b320134913526d83d240940f5526b8092165c16381c6a4d315e492252678f960dda302c605047549962b185530d0d48b62bc859f245a4912931c04d0741417e82f838ea437486c0d9513f8aee44fc2ea518580de46128edc04b23b548a610d9228a29f16ac8a7526182f644a2853c079214d49661569258a4bf162437385eaa4bb01dc3d2525b8b0a0e3a1efc5b707bd49662c181b2a4af0494166525587f6181a929c5b70bdd494614c82eca15f42bc184521ba436044206bc06f01ad0f7e1ef82d2a49f01d4914524d8b8a07a2925c3c70ba949261e083a6a48f0e3c82f85d4a48b00c412190eea48700dc15581b2a483018416b81d2a47f165c0e3523d80720f0c0d990a3225948ee14c836b05d948e626484aea46f0d248225235824a405a919c13d020548c610f803f00d648a2917c58d038948b63ce88250ba9) (ReplayFast.packedGroup 6 0x8cc303535f826614540c35359872a4d3a9a9c4db08414d3e0928486a69713cc98a533f853205041765323836a4c7e1179004a61f0e5424353078ade4b2c0f182eaa5bb0ca412d52d98576096a965c6a90d6615ba95dc1b504514ade1178254a567140c98f50cd8dee433266ac21919a94ac619e933ea55b142c991529f80ae4d7a91ec5852479492e2d1924aa49f086c92741178096045a88cc677223147e62cf91f897b30dbc5ec528f81064c1a941c45b260149fe28d92aca4f70d2c95d526f86924ada916c2092459479e02e91e6852f068c14b422d834208b23acc1a10eb10fe61bf83f88f630dfc3d851098a36442284fc363213d36061a68d809a630d1c6984cf580da33d292dc03924b547ae032927aa2e313bc96e51618b6e45c27f9c03723d53e160fe91609017018c4054cfb9fe61b4c36b8f84857f0afc67d5249870a4e4a90fc04d243d490e282930ea39f087c93f512b809a44aa8d6c369201a402428d9109030e1a3409784aea2eb0dcc31581db20ad446614c9118a2130da439150ef868e13cc3c4901302ea4acc80d50ed869a049433e82cca197075c891509f8a264a3a82ec51f06de1ce2821c4f1262937de28d900d2012061c16d87229bd314342984de38cee1212682c50910b9340e6828d0309c9126624c81869bab0c5c12a41118a4e0dd439e814125b23482049c093005e04426e5c5311b83432c3914dbd86d64a0a6d8c52706ea1ce26d5c4c909a6364633b92ca9b1343542994d8582820db41744d818ce21c526bec27d0502026c9584d7386924a7c1654d6b869206d494f92b69ab70cf494c4d3189e605da696c6190e3134a635591749a4b2e6c1458c369a430dd48e74419880e10642724d17831a0dcc06e4d138a3221b40c24cfb81fa49c267ac3e12729335603585c324dd2b5e56b828b15f5212e0b5816d109524e62de862c90cb001c84d476f90ca07421d3c62d0d5a4a9a028c66f0e2d009e013805119c903866e78db90782377a028c3a7270605a488783a727064e646fb8cfb00a20efc20e816d02ce02fc11e841719aa1dbc3b680e0874f0214028d369273237dc0b3816d082e02fc67d841d047a24e48c0805100da01ac03391e3074e4dfc2d98d12874f05b40b380bf047a33543b683a6927337dc9cc841d19f6105c49c8cf5011e345c1c293930445345e6fb816d02ce02fc11e8cfb19aa4dfc68b8d6b1b7a1db62c2876c99eb4e646fb816d02ce02fc308823d082e0144036806b00ce43b46894939a73237dc0b68167017e185c2f780831bee4e6420b816d02ce02fc30b85eb238247840b58d2100463494372816902d6137c26c84ab064a0cac17581591a4a059c0cd874302d222ec4cd893919ea2702692c16709b213440b493709a43059c26c84d102d24dc46fb816d02ce02fc30b85eb02d61364192832b09be05a437284ab05d6056449a8d511b120b5c16e8daa9a33057425743a79b6236d46be83a71a41345e0b3816d017e08f468b85770eda41740704d17a0ba1dba3b6c0390ed9344e66a8d171bee059c0b680bf04a2344a68bc4e309b2134426f8d911b8237a46ea92491a61344e070876f00be1e6c319914f1ab603b468c476f9b6a03b469040e19e4e03b468b405f807216148774027a6d2009c6fb841d00be4dd2013c02726d2017e20b8df6804f009c02f80f51b95017e9b4805f0ede349202fc0731a49009e9b48df701c2009c0158d131bee017c67dc16702da094405f4027881e105c01340e19bee4da420b80e126d233ec69281691a3b01c48874cfb865e0c940b4827d01ba3492070d3691bee03842c385fd19f6186c20b82511a2637dc20b85b30bfa18c412f8d1d04ee349607a8d289a3b37dc20b805919aa03d46c2934f24f6410c92d4d1381ea3c9a67dcdf726d2017c0b3816d0c3202fa3fbc01722111db61c7906721dd017e0039383008a011c0128cd51a5a33ec6b993a11a4a016468e8d130fee02043b8876d0fc2017a689c0072706010c6894d1d81d234723b8c75f0ee21e8a692c0e91a4935ce0039383008e4dba67dc0e119f616e40039383001e37dc2c385fd1ae643fa67dcde3000e4e0c006800f1bee03842c38d81000e33ec0748d189bc734b40039383008e038466a8df70396015c9b78de319f64d4c84f876d0c66453c0e885b11ba9427e01280809bc7001c9c1800d001e161c6c0c5fd0b6615bc6b9cd630bfa0034007831d09a218b48d68d729ac702ec30d4d2d81c2001c84f80f51bbd1d7e2c2924281c337dc9b480e1083a4db43af484b834a011401140e181c21d7e9b48df701ea105c6f140e1a6d203d4070875e8fef03a469040e181ea03849b48df70fee01cc20b8d288fef34b407087f71bee0cbc192934b27111fde696857720ba03a468c87f700ae212a696c0e1070a4da49c980451a5a01e403e832f064a41746b14d2d80f24d646964d2981d234a2696c0e91a59344e0748d129ac70a041148cce8fef138c26c84d109be4174698476f82d2443a070d369273e038401680f50ebf4d3c6fb40e199aa37dc0b3816d01c203d420b80bf0ede08f412887df0ebe3c9a3b7cd63269d03866fb8cd5000e03843eb8d6301ea4d3a070c76f02da05a402c805700a636040708d248ebf1d7c3fb539fa6d237dc07a939f082e37a29d0c00720b94e7e6fb934f19aa4e7601691af2737))) (q (q (ReplayFast.packedGroup 6 0x63c81793f4aa0b05ec93955038a360da40c35501869a19f427e871aa9ff0da46fb54fd82be53ea926c369249904ae1cf812b2105325627d842909b6122263dcc7b192953eea6f803f0591496e1df925aa9f315742f653d58abe16ec9ea8022a9ef080472254f5875a0fc2a44d48929e716342c482cea9e34ee462b528d86be145c1bb878d251953be2b1855b0d9553b622d94eb872a420a63dc44b18f553a686f93af0dc21d42a73c58f0c3553960d481a704f9538e291873ca9c30d2c9d6812924e54aae97883690a364aaa68ec2811a3a09f2a6fc2c9298e0712a6ec067221d536e2c9861aa9b30a6433a8665260d457637f915ca9af116c27d8395090153562ad861aa9a7290c64a415182a2052c01154d1a99e01d413d53cb8532510a521c3612775290637e93ca942b290450a86911485533e140827b299b16fc0f550a989f642a2302c0a10c09532e338873f24854c76281834b2639532631e85f50d01513623184e4824f0d2c093944ca8cf0db4a3354c58cee13fca625273a98e49cc16454c78592165c166537185324dc2a62c129202d4fae165859327d5530e8049108a8970484a2554c18a4a0642a5fd01d203552f627d8420a97714940aa8190a973170436354b78b861b1a5ecc29917b1501ea03934aa1ef1e3c87b54b585b649faa59ce3b1c66083472154b18992120aa57c4dd099e120aa56c527205d523e2d9948ea95740d41bb54a98d2a116424cc51509314ea69d48c568883145c2204827905e209aa53c06700d609eaa52c14525c9528e19482bd04a951a61a481c128d152862af85650c5951de1a481c128ed50f6346812f287951fe2da947f0d8d527e108821503f63d1271ec1f91c7952763488f90a9371a3c93f4ea9868e407a74dcea905b63a6aa4cc4610d4e19949f654978dce1d1a9dad3b518ad50a61a49428a8770da428d943b25e1525673282091c7151be1b4946ea8570d1ca15549385320ba2769ced301d2399a9e1c06927854f6e1a393daa8f702a4a3d542d868e13cca1650f790c61c2a381d0f70e05524666e821319d1523e2da873ca91b1a4493f548b8f1234c2a32d4651c8952262f6885b0b6a1cdaa43c5b50d8d4b7e1a3901f0f1e4b7aa42c46709c9520e28a8369213e04cca1d548186ce4b02a3fc5550bd90aee15d8334a8fb3d1c722820b1e3951ee3b38d30a8f30a6435782eaa54b0d1c95254778076094aa37c22f04f6415c060861d28de4932905c06b241551d6140827b0b7e51ce03581eaa8e31bf42b7546fa0164bc2a36d4270ade4b2c0ef82eaa7c70dcc9f1546b8d5e36c2a34c0b704a5519e35a815505d94eb627f93aca8cb38e40fb8e64a8bf0a64a1290250dfa517a9edd01f203604149ed52d189f64b420f6c52706ea07b2a31c33d0e0d4fee360873ca76b4ee49fd86192769518628b8722a8bf0a64812836b0dfe4c1aa2ec67728b7049416754598c5643229f1c62b0c524f8aa2bc675037a0b3aa2ac36b02d205046c2833504da3482a29d02f21a151462e1827ca89f457c9dd544d83760b22a25c1bb059d51261b9862b04fa511e2e193aea85f0dcc293902f0ade4fd43158284a7f750bc65f41ed83da4fec9d754458646096aa21c1d71b094a8e28b92a2a85f50bc9dc544186ba4eeaa1fc147075e12c2a1ed1092877402c0c354398996136c2145437824a0a6ca0c543582ba3482a19c15d1a42066aa18c1ab27cd508e1af9422a85f0d24a148bb5045e0cf49d493b5147e40c430484f3015250b6384904d1a6150ae809878909e634c438480a90c1248da952d0130f120d2427990ef1a621c2419492a4a85304749ee54278dfe08cc19a54258692070c33a82caa793146c9e4542390b2218ca10cdf7273d471e09f91c6a83f019c04753dd817a4f72a0ec15f059d506ea0b83a5098a1272a0cc1392589505e22583a50879505622d868aa82702a485a541186ca0622a07c16b05364082a06c4f3068e501c0ba53f581aa4fd2a05c1c102420b3aa04cf591e120b5c7be531d824e4c72a03d04d203550160368160a80701d40f454018d020b329dec4fb27794ffe167921f090d403e8078188a7fb17f412a481f89f640ba0f6c1ed103e01c46904bb585162ed28cbc551232d4fee846881f00ea06429fcc32906360cbc90453f786520c6c16553f581a6008a9f9c11300454fc61f8840f07dd4fbe2f486f0a7db0a7432453eb85960b3402481c4a7d3268c4d3856ea2df1ab48b753e78536008a9f2c93305f6234a9f0c52727c14f8e1a49021208e0a742b753e182b606429efc4fb072a4d4c24053dd8a0605fa9edc64b05a14e9e35f93a6a7b3076406a827ea7af09f49e78280a7ab08d4142538f89a2138c9c78426a413411c9048334a7a7011489453d180e60fba9e7c07103d54f36115825aa7970a7419a53c9819206220c1c13303054f1e2aa85510d954b7696e82d0a78b190c2b753c380ce34829e0c3f307d601b484041e780d6079a9dfc0bd147d4ef61ca8420a777032c28c8188a7730a3c5b553b79b624e5c86f53b586920a2c9d48bb5276706d495b53b18c3a4ebe29383750e794eb6094817ea75718ac2b753a985222c529d3c6b90add4e960eb808d044d4e8e1199254a7430d6481b539f8ed20dda9ccd01b020a192c24353938a2a06229c4c62924a94dd61a780bd20894dc61b68334a6db) (ReplayFast.packedGroup 6 0x4fbc37793610c7a357a0a5c77506e208bc0eb8dbd2196415ca50814b27e9499ea788bb501f2107c1b8822f04ae5444a788bb501f2107c12b83510e9a0dc493390570bfa18b42ef8222a4cf1b4413b8ee70bd20874851c45518f6307a773c229011a115463d90911e4e3a347d98fd71f9e16a42bc92691da7428c2e9441f86a20c641269443083d1dd61b885610ace18b4a72441f8e9a0dc4117841f210a09ec0ed90510eea25f63a690e10d9e1bba3bac5e9043a115463d8ec701d2397220fc0a90e9a30a406093b501fa17a422a8c7b1efa2fbc17a8c5681fb08a49da807d011a115463d8f7d01ee1dd45f78a3f2a4232fa07cd4f1176a03f4822861929e22ed411780fd208a0dc4a8893b529e22ed420f874f045e03f412981b7034a25f493381b906e205a407c4d5f83720694ac84c1f9d1a03bc72e40fda9e203f420f874f1a5920e68708cb481fb107c3a58bb506e253c411789a3183e03f495b9511256e4ed4933816906e2268c1179053017618449fa946d2b2215bc82b85b3044503f69da94f1176a107c3a583711346307c933822f037203f4842827b03b6086441c905110ae0a9407f81910a4a30a465a8ed290730dc40b4915d28e20cd207ed4f1036e06e49da8bb5083e1d2c0b483711346307c933822f01f354249fa905701f251b441c868301fe03f43a58c499892087c0b04c49844e023422a8c7b1efa3d647848fcf1fb244e47734c1f817625f61b881d720ae52841178dbd01aa034c4be802301f220e220fcbb529e2107c60f8619208925f61b8822f03ae36f414f897d20ad307e9da8371045e357c60f908504f6076c624860f0c593126117837104f605a437c8335256e086481e9271057e03fc0b04c1f9abe05a41b8822f0df20cd414993b5018256546968619207a4adc869864b0dce06b41138bef00fa02a40468c7b01ee1dd43c487b7277e0cfca9782b518920bd460f5595a76a05a41b8822f0df20cd4ac990472a12186495b4d5f82d20dc437c9047045e0cd40eb8dbd053e415cacb897da9424fd220fd4f1176a4ed44be9267083e53c45da822f208a0dc46af9511aa2242126afd4f1176a08bc1299045045e05a41b881a5036e4fd4a36874d0372564430890571abe15ba20fd4f1176a25f420f5267912624544a989ad12660cfc1af904b05ea499aa84c0d501a60dc40b4822f037206dc011946d2b21107e4d189a7176a0dc40b494f1045e414c05d80b5083e421413d905126c60764a8492b70046457410c80ff01fa058220fcbb529e208bc05d90530e9a0dc40b493f501f251b4ac8905710720cb407f810101fa5654205841f031e1392acacbb506e253c482b80d50e9a4adc6af884f8e9a565484086cf0dde17a410f845518f639747738f591fb63ecc4278f08ab2b14940b084ad011a49d26afc5df0b761bba41cc37102d2457419a862d1b3216ec2de818b1c22377441c8d5eab2308bc0ed82770ade184492a546d8dfa0a8c19a497d86e208bc9da81d71b7a415c069861d12fa51b482282530bfa06940dc81b72b2125f64be891512a626b428b835f0e4a21c4449546d845e36f406a80d306e2075c82b81692b2e414ca5090512b2a51b2acbc1b700760882acac5610ace18b2a36c023053e51b2ac9c56900420a92ac8d2cb02a24bcaac7c45d0909563619b957e8e171824325870aab17050428081690a4a116c8a586c309ca0fec86b55898cde40f2aabd01f20360414aab55878d1a54eaac2d52f209a45c2438c34710e1560e0db80870451209e413860a90e321a4438939faa424e7a5dacbb518ad014627e8050a0c704348315581836e02ec12b557f86be55f61818376aaf71f2480492c0aaf30bd417e8bf098570c0c61555778e524bcaabac08d02c155ceab18d28aae30efc22a556f88321202ab1c5012ac555a617a8c288e4f55a4393556d86363472ab5c66f0dd555a630e8284aacf050469045c78d92171aab2c63d0d8d558e309866d0e254fee1b793faa423140438c87170c1a184c90855618b6e15baaafc66f0de155763378712a8d71cfca35555b800e036aa5dc36d297555660979553aaa636f2aabc64b202d555613e95538652432aa90c3472a41554614f90caaa9f117c22e82a48c0b09c4302410b83ae4734979818b1b79041e083810b0eb9421e2c7908682231abc08855458b265512aa6c1e104f5552e117904504aa0114aa4c58d038d551e806924caa8b00fc0e3515fa2be4932aa1c6b5029242f466784b0aa834ed45f7553f8b1a095aa9ed4eb09b64372a9dc64b0dd554e63398663275554de0d68256aa6b00fc0b055338b724f3aa98c2b1203554be19f84f1021a05d2a96c6a51a520a941ce80fd090d54ae3c495298f96549e1ac8376a0970d1c27987892026412aa69d4d3155d4d7e1b0935ea09734c4825870884570aa405486090f8608ac12c55258ca63e3aa91c5b50d9d48960269224aa431e24809901f055e406aa8fc5890d05418e83182b6aa3b19cc2b750f789e60d1c87b8d30aa37096412a8045247d546678d95190412081c7265519840a3c6aa8bc4d508455456338850127d5544e0228043059132d6348869f1969530ea6187c8aa2309ec2fe81db0c594eae31493aaaa1f16fc31652938d224a4a9f5c34d27d61c6aa86cebf1d12038c72a550b859a0124165550984f60a04a5090feaa0f)) (q (ReplayFast.packedGroup 6 0xc1417d8a8aa77f0d949aa4a8594ae2a5417f8a84a7733d0c1328f82a633143c1ae9318a7530b3431e94c728014a0e3e384b6a307142424a4e7f9d66392c0718e7ea03f004c003812c999b198ca8e4ca589fa55725e2c169230606425dac4fd21ae1c5a4d6c3470f12404c6988ccd01522f124d5c65519490b8e22d91ac8097012c9d442b3828a0784177404ba76a26ac37d8bb506e6012c0b394f1069e08bc19a829305c64a0c5f78c57203e26b419b87930f6e0aca941c9ab0df60dbc025816729e20d3c5da822f066a0a8407e86291b7a45d4171928303724fa2941d28f221e094a833c58720b11d7e833875ea4d3165c341526789fe4a0a3b8c02d0ee1460e07f833485c7064c02540ff85c603fa85cc06f21720562025c04b03de4ea28b4c0092ab544ce004800701b143ce81793c509c91c5630a866d0e29428e1f78454882b088c20a8220a0c7148c97d501fa9a630a207fc0ff0c8a0a920bcc33f09e205e2696c4fd0901330609d9550997f19dc92b4ca3869e4f724d5c9ab2751307e89981d497e307dc72b4aaf86ce4f2251fc525229526ae0f789aa856f0cdc15b49ab998226ac62b93b5135a315c4d58bb500964ed45f78c29066e549c14a87cb0f6e4ed45f78337277208bc159c34f017a4f741298105035a0aca4d5cbb500960dac0eb94f128de26aa410c19f1042073a4d6d56917dd26ae0c98aae903f0cf438447bb8b8243ca320c3ad08a90b7e1b581d706d2146c865943d05d5042e1a88d2c80974ea40cd881f176a53c4025810b276a1eec37d822f06e605a44d682df13561d441a883350c8205a411786fb06e60d4419a93af25b6415c3228bf08c830d4481e90530c824eaa3ddc0fd028255da16fc73f197d042e40f870102161d42115c29506b2549c3dd82de821753c40258bb5103e4ed45f789a7147e307c394810b203e315c8ba95850c520cf44d18c2919464fa417a83592a720ddc88883190455307eaa08a3f134e1c049da958506e65394651917506e6307c31487292a72407c2b7845d222246ac15193e102464fd260fd0630a4e05a49d792db29d24f6437280d3183e560c84494190045418e1b981d701fa1abc17592ef0542414c9d5481f903e066a811c3510cc21c5a5e7c61d01f9207ea78804b176a207c37d837302d226ac86f86291b622f3c4d39022979f4ed4a78804b176a207c37d837302d226ac5e78351197d2f3e0b48373045e1bec5e75023a8864e9c18c90529357411c1a889aa935b26b4ac98cbd86a20cd240fd541147e012cac2852702d21bec40f89a329e2012c5da8c57067a4ed486f8db1214605a48318319288620e461490231979428e86f86291b6245d4352901f27d1418e1b9822f0df60cd482986452755407e0dc85e5044608a413b94349e7746ac773c4db18013a56a98901e980313ec2148c01084d399e2ca868684571bd43e590130f121f240b18d31203e406c1158ccc994b0cfc6524cc38b2a46ca65ac1ad27993296831952e98f740f430c87290d7a4e8c86b4c598d2a1b72624c0190026036a615c6ad2295307e27d86fb2a9e54b41fd84e498030e5422a4bcf979e0cd25f8d0532b212f3eac9822f2892437c6d886290c8a414c2b74bc58c12095a40fc81f131928562c784288097012c660497d8c8e118c152495386a21864a8d903c80972c54025819a907320e45e79579178920e641c9579185520e662c82f918011dd615082ea8297075c1b5946e81fb075c1b5905681f31194324404ba9e203e41a88319176a052c025824d0e9a0dc411780fd210a36f413d8c2903b6086482886c71072399a07ec1b90eea1d341b893b512a630a44be9057294241443418857031e062c624815f01f925f63a68219109f3a3c0778e62883f357c60f40fda76a25f2025d4f1176a03e41a8814b083e03f412b83710096415c871822280974ed45da94f101f20d440a5841f0632254c61480fd04ae1dd43a6823d03b6213c0c7818b18f608746af8e9527ea012c4bece67142a32d4348914b19862fc4ac28ca48097161c2f583bf0d921b1c2308161095a012c1ef897c9d2b357c7738e67230632d2733ce6701de3a52773c5870bd60efc3648463095a0f7c8b4897c9abf03cc07a8e2098f74ed413b94f11dce560c11493f5011a057ca0c845518f61a1488f495386e2075c86582eb20ae055487e441f8eea1d341b8822f276a42146de904f29424144614868310ae4ed48708cb51f223cec7ff9579055a2f3a07ed4f102962ed41b880fd20ae413c11182210b66105604685ea81fb2ed40ed94f101f20c641a8874d0296107c61480c101520c7c9da80fd109e02ec20a484f8ad2254c4d486c72af2527220ac2770eea0dc41178d7d027208740ed80d501a61dd40b4823d031e105442785eb2b220efc232810321121a1432486c9095a45a44be80f51cc525f6793876d1f35213e2aa85e70d8e31ec7ed8f7d05b63c2220ac455082a10142f384e508ca564220fc0d30eea0dc40eb90572942075cacb81512195052e5da94f101f20d4418c8371045e499c0db814b083e421413d81db043641444be441f976a53c407c83510632499c0db814b083e357c5da94f10eea06dc1b8905729424fd461480d50e9a062c42785e908aa31eca04484f831641443a682270dde057c2dd86cf08c6213a6afc3510e9a086485182190436) (q (ReplayFast.packedGroup 6 0x1b8caff865f03de1e847b48f1d1ece0ab42c1854c8f434564a3e821f0dca1e840188f328f434564a3e86e50dc657fc32f81ef2c163fd436882ad24b21e843e0879b0c6658340ae8f02ac1b0c2c14591eaac1751f410f86e51e6545668ac86e50822582a8acc6e51cc51e9e3d3915890870b548ac465f88220874427454d8362090c3cf87a1105e210c32f854d0c15582e0778e8ea8fb0efc8e9c38d23a53f067318fbf07923f3271cd47d03fe07cc71c48cb91963efa778c2ab055a3bc2781cfc11e9e542478156099cc63e9c1e78fccac0f398c1e28fa691973e9c1e08fcc918f0fec21348c3918e232c17a88c2a26b405c1da51058b624412418c033106244d2b02c2ad048a06ba2a4c65f0a924902b00cf271f923c14a848f50abfb3cac7c08fe900724962afdc24500bd57e61568fa2a8bb0ab47cc541d9e4e3dec76dc2b11db53ff62368eee871b17942c685e30dc61b9434695632bf257ec16781052bfe0e345828c3705f6303c98686b50d5e28ac63b95fd19010e36372858b1f4e3ff4a2e838d2bfe1b8c2c686e50bc61794a0e8e63078a58045788fbf095241bcb01cf1505ae3d8ab00c6d105aa3fd48578f32a83b1b8c2c6941d2bf55176afd85e50b1a3ff4a2e8b0cabfb144c97088690f123aa2afdc5e52bf63ff457252af8a1a4abc97055fb8dca1b8c2c6858b2bf657f4243815f2bd557f6afe86e52c020ab47c456018b1a3ccaafec5e515f2162c37184870dca558cafc868d2bfe0bd457886b50d5e047c5888b1b13ce144c80d904925c157ee37286e30bca558cafc95fb2bfa2c32affc6e51f1157ee37286e32ac657e4afd8c4b2bfb196c7fa55fb8dca0c047c455f98bca31741488b18abef13d424055f588aa3f32266c4db099a1202af9c51d256957c62698542a72b57149ca4dc18a1a3702af7c4fb090157b67938fd9055a3df20f4c06b03d157ae7c48f8d9f1a3cca7fec6e50b1a3e241028f329f1b082c7314f379f1a3cdc1568ffca2a313dc8a88542a2ab3cc48f29154abd313d480b52dd869206d496e55e78a1a0cf4299880d101e402480992e10e0e1a3432586ecabcb0cf46f48dcb101e2064809876928c61b541bb55e38532495a428c85128c5578633895b8aae71cfc6528db10c1a55caaefc3730e6d57762db83b4abb712dc86a957eabb3183492a55d78c2619e438d55d586d24b02ae9c3372af911f6295847ca6030cfc0ba44ff89fe4c0238ac3510e29060e1b08182a8330454a0c5389846e4e22951c367254544661a5911881f30a8c07c55d1865e009c304831d04b135f6a728d7c8ff7144c3fd4aef825e2bba3c2c0650f093cf619d8f3c9ea708240f88f52a8db05aca3652c78a1a4b1c29855cf9ca20f3472f55cd94364cc452755cb868a1c1aae4c149233156ae286850f14b952ae5a7933116693cf6a5581769403044c5004e478b1656aa71ece3d1e7a07ec7234e3d842238f2556c50d0a1e142455653bf81924efa877d0ef1a620ca480350f186ba43c2a08c0c92821571e9bb85f09c3703a407280ed1c35384e07a80f31c2557160088007017d5476a8e8532ab8717142b755c181e603b407a8e12ab7f143c3c38789201a56f64078e6d831203b42994e1d9c3a38a40778e6cab77083c0fa8f52ab4b08e43035409a812569407a8e28ab4b502475f53c9a7923944ad28e5e9c3b03940748e1cab730d3438d52afa55e21ba6e0cdc10a654b1e963880cab6f143497055b586420c5c16555b3853a4442ad3c1a52b4d56c6282871aab5f0d7c86653ad86964eb208cc45f023156b622f8158aaa30a74aa8549187a23e529b8c16926e1228e14888a2919b524410882151b492306466828b118156ae02383a0a93f0d240e0940b293e0b22ad4c33b02ed4f269e48f9d078a3ed2ad3c1a904a956961e18e52a7930f2c1e88f9294a34f241488a50ab4718240135233a7364522500c463246527be50089f5051627ba500c28f050e2802ad0c2451e4d567e0a49492ab3b567410882131cbd567672582151efd566e2c4858d0595566607a80f31c39565e2c583a0ab2b13ac2748c4e98ab1a4434f8c54ab2741a438355919df63e1c16e8f42a9471a547894e199c3203cc724549f8692528a45fc8bf051e232a726c34d26661c6a6e5c50d1b9538eea4f8e4d03fa084c71d4e4da93e390c0fc8e4cab071404210548585360cb414e94849c6b560c72081f11c69560e10381fb1e3155e62818420a6ef06949bb476b8a1e1dac0c25577851e0a2c471494fa6be253aab4c29906de0ba208cc29b023155762c9927ca4670a6c91953178a1e4c5c0c2555b85ce09faaa8c66b2221553e16782cd06920712aa0c4610d6e12ba51cc4eb09da13a451c53f380864fca545cfa91f860f2c72a4a8586de1cf252dca851516296c17e8a54aa630dbc35c8774809f0484027552d80da00fc047551d8f22061aa88c50f262e061aa84c2d7215d403e1ae900ea9e300fca0f51ff8df60a648ff54d38a1214c2a59d4d3042e0804a5954e983160582a69cf291cbe07d47ad549d8b2a1a02a38c1c30b1235ca916d22d1e4d51be2c982cea87b050c256543580de01c4a494a51851e29429f3d04727ce0cd2a04c0e901da3952a00c55d0aa21a029f0c06f00ce05829eecd5b067a40da9ecc50f06ba4f36299879103114f2652b828d14c54f160fe91ea9517) (ReplayFast.packedGroup 6 0x376c8b587ad05e24a7a206c4d7064e1bec19684dd1b760f1420682eb120224242f48971124e1a7c255896692130cb419382eb03de1bec6c582d9128624ec3478cde92030cc41938d97120209f44848e0c881b103437e86fb19e71b140a486c699bf450488248fd9b0e368c0e681a519d216346798e7311fa337a679ccd906620c9c19685b50b660bac677827d1c0e33b247ec38b1ed2338466c86ff0dfa15bc47e8cef1b3e16c403281ef0dfa1bec67986c523d21b1a679c6e519e523f666c86ff064e1bec196868d05d6408447e8e92a0430e2c6cf4f698dfe1bf41c295609ecf0e143dd4f038db237f26c7c04d26c9240637d94a091fb0cc419386fb0c3a099413e88fd121a240434885e9136d361e0e693489aff361c6bf840f1b1d3a4e3168cec9d0f0f448db4dc58ae6174a6d6cdf50796339a423c32d064e0ba40e684d709ba0694113858d108e36b42ef85b30b6e12d47008327065a0ba46e28e8717130cc4193827d0df6360c6eb82d917113a1e198832704fa3a4c6a482db1d0d3a4e37d82d91d26355c5c4c26517122e143478b8c9d270b64743c493184d3716198832704fa0cb41748d7b1a9636746d382dd09263a1a6d6c1a5065a0c9c17481cd044e163442386ff0dfa39cc6d6856e9263250c498868f127536b61c2832d064e0ba46cf8dad0bd2368c6c5838509ae137425a8d530df60b5c4a1893112761a3c7004dad89ae13741c284b5065a0c9c17486fb124e259c4b88d5d8d3e36b46cb82d71ab9367e6738dd1078a36ea423c6ff0dfa135c37d85b50d9e4d0c2b741cd83de08640e683bf1b8a05746cf9285108d3a466dd83cd1bc1211e196832705d20cc437e84d70df6137474984ad0c5e1b2436786d10b7609f46d188471b06353c6eb82d72715211e1e38d8b1c16211c0328809229e355a6cfcdc5039a08640f78e911d2618bc6cf8dd09d2305740e683bf09ae13749c04e8784ca2e12703c2d92715367e1e38d8b1b46380470580650dae442c423c573105518be6e883c31b75073610f82190c5e07bc42386331b4a36340e6815d1aa9073637f86fb00c2490416b914f0b3a07346cf8e068c5f211c31981ef0dfe1bec0ae8e870b4a354c0309241228a07448a78da71b5a097c3174e878432362a73dc6d71b45211e10f821903de208c4238df49ce71bfc37e81a5070616642b74dc5843e37d26cfc25f0c6d208613285f71041211e37f84e10666135c26781a51b3e0e1442385990f76368c6e1c5450dae3802423c6ff0df6211c6cd91af1272369a423c3850dfe138437e833309ae133c0d288470f7615bc2ce85bd0bae370c6e286d72189175e2bb91af0bae1b5c70648478b26165c42385a522763652423c84723da38226cfc6ff0df639cc73d8e931d22097c6cf8f031d0e16ec3164f039e0645246d94f038dfa1bec03293c50f5a1f9c882848d1e06151442686d125523712781c0650df615dc688883f0da243f47004d9f8df21bec6ce8d9b1a2215dc368924b1b3e36bc2a087469d27168c2d28d828c5f16ec3174e918df6037a743cd831afe365c36b8d109cf71bfc37e81a5070616642b785bb1cf635ec6cb86d70a8939ee6e88e7980ca368c4268e009ce737446fd85a3235e17542b98dbb1c1f362c8498e0b9bf2103c6f04d9988a6498a6bcc5b103e2479c31a805e8edf07f4032876e9a7701740fe82630edd34e6035803f0432023a688c577078644b2687c6e3224d1dbe2d2876e99e30d7c27595e491c71bec9f14865819611349ec47bda3a617ca3d0c34d09f24ba232fc2fd2a4d11de01682170b4644fa1d3c3492042509c31840258dca51f41d3802507bf08747b140258dca00941ef96071f7d0f7e37283bf004a0e9cb0483df0a92424472243a78da21b9437195ff28fa00941d383bf1f4e3fd47e684772c0e160e7318fbf07be15260748ed088ef07bc10f8f33007249643cd863308ee12a47df85b123d6479c12f90a11da111dea848f14874f07bc1df84472c12232c10f821d09523d8c7d38ff51e663c5401c82d700c249643cd8633229e07347f8826324ea3b42012d47d0dca0e9c0128f63043a429c7e040258dca0e9c0128fc128fa087c0f795ff0dc63fd47df8f33055a160c23b879b0c6620240ae8f1488ef06bc92282451d1e10747f640258dca380c37286e3081a3fd401283bf09523c54a3e81ef2bfe0e342da86d11e66069493184690a920abc77783b507061a9c25284770add152616b83090f7a15243198546804b57fc37283bf09523c5416b947d03de0e3436882ad0b0600941d08469061215263df87bd108218cc2a4454d86560c94174447787f611da012c025215d10363728e04874f0e0c1df838d0b6a1b94208854d07be197c2068327063e1bf419886ff1a760e9c2b78e0f034a069c207825b1af236641428e0b049209ac471440d8a9a0f7c20886e5081a34e40748cf100da4e0a206c3bf0a9a10342a683bf0b6a219232fc54d08221b9432f90a71cf5197e20886e52bfe0efc2a684a91ce6343c3718e931a2251f40f786d105ae1034012804d215e39e2206c65f071a1b8c2da83a1081a100423b91348cbf1294953454d882251f40f795ff0dc61b9432f9159043e103c2a68e931d0e39e47488e7b055a160c12281af0f3618cc404815d1ce515361c683bf22b201041d08469081e51f410f86d10dca))))) (q (q (q (ReplayFast.packedGroup 6 0x369a019c265174500b62a2805700660bc46dd8da30426368c2ba85a323da20943eb8c0d005a350c0af8ce6805b00b41c74033806638046fe85970b9a1b847024477960e2c0432d8ae0806736ec17880331bf615dc02b86ff0df6368c23b950f1b1511de032883e806738141788dbb0aee18742d6868d00ae000427084d7099e13746d1847719b6340c019821320be175a23bc05705e239ec6fc91f91046368c6dd857709ae0e8c34684dd0956111c00082130a8216b41be86f30df21bec58d8b19162a2354588871f09d614b42478697101a1d4c2fb85fb1996131a178cdf508ee0bc42c683a300021bfc37e84d7064e1bec19684dd034a1dcc34684ab0ef617346fe8da30daa084458e8b1311ba1a7c2b78af30b720baa3bdc58d00021bfc37e81a50ef51f061088da28ee711dc178858d00021bfc37e81a50ee61dee2ee856f1b46084446d47738b1a00048ca8e008ba707fc8b545cd80021bf437c926b295e1a0223bc0010b1a475402b8331064e431c13e8b0505122e6a21dcc6b0c463202178cce70b1a0e8c00086ff06621bf426b832709ba00fc1f491d529e2023c0348d39050a1fdc2da843a80af0bc402b83bf08ee498c6cf454580021384267842319b6108223bc54508ee000402481252a91172e2e58dd08a8b11dc1df80010a8a17ca2e5cce7079237822a2c2f100ae00042a292251b3d151626784dd1bc511de23b82f100ae36b46e9447785e2015c67383cb1ba10bc602b8001007e0bc4aa4922508ee18bc6e9447780020bc4912803f2a92015c23b862f1b7d11de1e18df4860f099c5d142f1864e0bc403384d700d20644035801700ae1bfc19886fd065a06941838d271b06353c23b8dd30b1a15bc13d85b504c60bcc6ed82dd1702032c538447785e201a402b8d4f00d6360c0338d270002135c193832d1b46064410082d705d229540658aec860f0bc4153832700ce01a4035800106620cb423b8da305d2362c1008d5310120b5c3d587c104f60c1c1458ace88ef0bc4193806709ae01a4035805700020cc426e827b08ee15142da85b3087712d4193832d05e6135c0c885cb1a92355c6a58d1504c610ec0fc8ad08b97173468d8d1f0b9634da2e6c5cd1af6365c6c9849305b6099c5c245cd9742369c70685cb83f2124c5774545864e0cc413d8d2f1b1a098c6aa8d8d064e0cb44338da488ef0bc400b86ff0dfa06942b7858d1be90bc6000803f039b0efc04741bf9b7637441e08de080af0efc02b81be810307f41328ad480af020402a80571b7e015447e405781020efc1e981cd05e2085402b440d8d4617dc41a884885e336ec73d84d7070a069426786ff09c20ccc2cc87bb1c01015e00081a51b76487c2cc8e73047a1f842ce85bd05e237ec739859d0ba6015c000921f047a2094411882d0c6646241d18bc9081e37e2178cd7f1b2617dc4138dc4839b02041c283bf0dfe138419984d7099e06942b885cd0ae6172c3f087bb1afe36ec0008327065a48949318bc10cee0bac6d18e0105b22bca040c08107a20efc0dfc1bf19cd00a66768cd906620c9c13e81fd005106fe000952c821f07f489b40819bea01560d2858d1ed100a61328ace8003103400083bf212200a46e84001837e00a420680810436374c6ce8477039a07bc37e86f91016000495d810f0a8a209441487d705e22fec02a84691a9e1a240ad8dd908da3502087c6fd0df21b4436c92691bb100060df8029010210340778cff008a03a469384770436374c2bb802d03de072489482a702de05ec6a0838f0fb61f7c3bd8773021e0004743480b837e00a4040840d08ee086c6e985771b3a00b40f785971bb21b6482f8544837f11dc040840d043607bc19684dd034a0e1403c87e10b2e06e40df8847101603bc0748d07187a34ba405c38501de03a462a880b1b45315619684dd1a1634d461ed129013605ec903405580aa3a1a423c84701de03a4683917d1a5d211e07780e9108e202c67c917d1a3d211e685917d1a69202e01686d92736151223bc477010200a420681a51b6601e43f081b9037e0e1419684dd01de03a467e8d232252026c0bd8023230a040a23bc477010200a420681a50b321f846e680ef082233fa3f0c6ff0dfa0e14ae1447781ea02060e68ce680b313acaf34029839a339c014840d043637d2014c40d03de0f2c23b8e730b86368c6e1840d08ee39cc2e181ef0796208c3f0882905e2016404080291016056c6a1480b9aa6202c7004477879607bc23b8d9b0aee30f4688924b0da2211c6d74c3d805a4e6a23bcdbb0796016423b4c138dfa1bec2e186c498231bf437d94b8981b0f0c7f942518dfe1be47f58d0d04a2536a5fdc57707a2459a5e4cf85229e37ac6e692751a552f062b985751c12103c6f649018dfe0cc419386fb0b7a49d413d863691fb03bc683841101ea3792206c1cd044e23f46d184d7064e0cb426e81a50b1a3da420685df0b6a17842d982eb120212ac37d8b8917822f246098c0d0d1e38425e4c6fb05fa30f462a8e1097831bec6088c8518f21a7c7084b898df224ee37d874892132f045fd8bc905f230e2480c32d064e0bac0d2858d1ed2135c26e89011bb612ac5c4490187923814423c6f90df61d1c2a08de0881b06942c68f6911fa368c42381cd0dfe1bf4739856f081a36cc0168d9f03de1bf437d890119e61b946ee49019b06) (ReplayFast.packedGroup 6 0x1d1c411871f09e60e0c46e83f9102a203c21b884687f30fe44c94437919a14ca21ac385070617a404683ee87f323743a388230e3e13cc0b186f5070e0e0cac2883f119a14cc406880f0f12404c7548d3120363404082802f08d604240548609098e10a404a85f9099e134432586d10aca157c2ab838506f215a41c18fa71f2610d443983f9122241ac3ae88ed00ca0b3c96e85451e9110d61c283831f2615942af801d086a10dc7d08eb90c5a18c48c2872904ee3bf47d28f490b5a1e1246ec82309e60e1c1c184c90a0e2374299880f0f12404c6988d010152182421448dd90461c7c42348cd870a0e24284850b0a1a25ec9b589888e8f208c38f88470e8e34c4433c789101e12da3a3c0a90e8e208c38f884712da1c042ab83870ad20e0c46e88cd21ba1a044338976919b208c38f88470e8e02a41c184f3119923762798383130a2336212850b0c1214cc8348d008e8f1d1c411871f108e13cc1c283891a621e2440785330a0e143c284850b115f22bca1e897a8e8f02a4411871f108e233446e882309e61c043048d010e8e218420986fb0f8e14cc283850f0a1640bc0b488ae91bb208c38f884711ba13ec4db84b7068e203c8099299132523761c38383085123569418860919b0e0c7d3471f919a150429e871e919b0e0c7cd8db71b6a209a3b3c9a909e61c042ab8569070620fc9da95850fda1a0c4c68861090e1d9c0828ea890cf19447cc47bb88a61eea411c82312d921361af8376909302342f647bb89ee1eea411c44710461eec27b86f3907e5614379898c908f15942af85570ad24fa241fd3b51229209e29d853f205d208e22383831046209c41ac80f105b1e248098d311a0202a430484249047111c1c1838507da141c411850b0a1225ea413c4f30a61208e0ae9342902b1e2480993991d51202e292943c8fef113445747e1a09a3402236c78920263aa4236901a8fb70e0c1c484f50fb6120c3efc64b020a50323edc383071257da3ddc38707064cd4211876f8c121d7e054942c8e3f0e0c6e38dc90a7240ba379c38707060e2427d8481297a108c3258609015243da1c9c46d0725161601b8585040a1d7c1c945cd877e161c2da80250bd515160d3856f0fee003c913448f88b652c495a44318dc2163c3869126872301043e843078db22b9a178c6d9215d02061028f7680af00e41c840338b82205a014c04d000249249a34001805200046f0402d8a823812000c02d0002487c198831f08224e1a014c033005a39cc01485c300aa00b473980290b8616ec2e0808100ae37447078dfa850b0eb425542519cf6380206bc347206e3402014c029000200b491280330b9242cc7008e7b0e3e2c5a014c029000200b42cc83830dfe1bf425980d721fe094458582851bf50946016859901ae00cc37f83830dfa43fc178802d0b3200a42598251050b10bc40580f319fd09460168599005212cc73980d70b86135c26e84ab19221bec64d8081050a078c60b869f01e60942142c2891745035e0008331064e035c13e82850df62c6c5858ad50c4637ea142c0550065035e0168599005212cc0198e7300ae16ec6e88e791b1501560fe82131af500ce014802d00660f9c6fa4033805a00049129263024a0c7c19682cd0cee17cc6fa4029806600b473985990706000437f84e10666135c19384cf065a069407a8ce119ba01543f087bb0b7a33a466c82eb19de0b6401440338746111c0168e73006616e42a24033805a39cc06b80f506620c9c66c8ce90b6609f4676842f0065035e02b80d701ea336467681fd2125035e07a802d1ce616ec02b8cd919de01944268cdc810300b473985990002069407a85cd050a020406b8ce0810333a419883270fc216f466c8ced04fa020206bc001005a487c3048331063e096402b83830b3239cc07a85cd050a33a42b98307013616741d1843119b21f6c0fe876f0b76097c677881501ae334a218c3a30b9a03d4142802d088e16641c180570dfe1bf487f8ced085e0fc4635430799d21bfc19886fd064e334469d8cd90b8a43fc6708ced050210c41834285800200b490f860906620c7c12c82850de6123a142c001005a487c3048331063e096419382850de60a042188ba305122c2a379c001005a48940268383065a13740d287de850b1bcc1428dd68de7000401683dd2a590a162e68609000200b490f8331063e096414283dd1ba6202c3798b0a901700b414283dd000248940268383065a13740d284331a4e1f7e033809b221e42ac8e393f302050a16000952d05091736000802d01ea39cc2ce804d00ae135c19386fb065a01542d985b50b721f6c1f39263011e53c4034914b03220bcc3ef85cd086310c42178d328fbf31a46388c0b29062a6a3edcce119da33642fb842f04ca45b4883477b895a1b222a2c3f100ae00044668b04805b00b422385448ee749ac240471f8426368a2e6c2851bad00b638f80551bea1dcc6f0877b005a374437f86fb0b9a24e4676477b8ef600b403e85c900ae00046ce821707de2c123bdc7730dfe1bec49c8dfa850b00fc30e805700020cc426b83271a72507c0478d831a4e0a14034826b173206440658a728b9b00042e647739bc2000438f85cd1b7617244668ce700ae4e7238fc02d1ba11bce1098d9c8baf424448045cd87c254b2247c6ff06620c9c37d862d01be16fc13d42f18426)) (q (ReplayFast.packedGroup 6 0x5444099801c886f07344b38435052223421fcc2a701c220fa11dd4d312cd007601684370532007411d843511320a6400781670696047416494df0002409414888c0847700b407081cd12d2222c275850d24f6192c1fc401d853200b40e685650abe155c00b800f003a18d4445897102ce0d2c08e86fb0b9a47fc1649227036a075c11d4635886a00b431a829110f118d614c855f0aae005c007816706960474a6f82c90002489c81285cd0e8e24322e6c36f28f110de0e68436870f07341c295c9070e10de4938435052223221c3c3852b9210dc19e802d039a155c007838307121734275838712e2227c21a84ff11c2265417d95270f96404ca3191710c9618d449145cd867a00b407081cd07060e244b48893086a13fc9f2898d2a4e1f2c8099171107d0e1e0e685cd070e0bd417d890f086a23121c3c50d09d60d6419e8385070e0e0c1c4952725621f243e7860920121f1c97085330d1a111c25584c90841173628684eb086e0cf4016870101c21734a31864b0de6549c3e4900925c21a3438fc74d0dd51bce275833d005a1734384860928c6192c2868359039a0e1c1c182fb0de610d44458193115a37dc4068533088e55e2379c557001e21e431ac11d261a328c0e245cd870a572421b81cd10b2218443187c70ed2173431a82fb0de625c421a88e08de70d6480483890a1a37dc97085330d1a44c43fb4635a01240341c295c9086e22144a1850d25c2064c34688a9096204bc29b45cdaa4e0ddc1af89428a8b19dc9a740e181c2114c20940e1870e151427c83830846007400780e10c32066405f457f89f2147c3a085428a8b07344de871f03322262209c1cd12d90de68248d5a83a3147425641cd902a0e0c0e886f3077e157c2ab85eb070615140e6881503a21bcc10e84131e920de410f87e103de1e9c7d34413870620540e881cd0a8a1bcc1bc821f0fc208740f783bf0abe0e141e080391ea201942098fc51196173492f8fcb0c6a3f22209c81503a215140e683830de608741e08f5106f2087c3f081ef2bf61e6c319880902ba3c121bccf6f07823dd20e8c1d1039a15143ae821f1e6620541bc806503a215140e6875d043a104c0f783bf07063e9c7f68e051c0657ec423879b1da218cc8a788351fe10de60e88545039a0f7c3ae41d18eba155c2af83bf0bd61b9492f81cd0a8a087410f8413102a07bc1c1882d0b62019443981d10f521e741bc8f231ede3e8c2bf960486f307340f785450eba08742ab855f077e17ac37288150826087c92f882d0b621eac03281d10f521e741c1887306f215f4afd8d691ace3a9478f8f2f1e6218ec16c883510423cb20e8c5650abe453c0e8825f115e442c31893b8915f15942af86311fdd21ce7cf8f2b1fd63e047f480390c6b18d488547ab902a073420985450eba087c10e855f077e497c41685b103de0e0c8f387a90f3a1eacafe8f9e8f5720540e684130a8a1d7410f821d0abe0efc92f882d0b6207bc8f387a90f3a0e0c3d5857f048a06bc42395f91edd1eae40a81cd082615143ae821f043a157c1df925f0aae17ac372882d0b6207bc8f387ab0f8a1b4478f8f2f1e620b640ae9154908f09146bc482d9e863c647ae8f61048a0ab447d8d6b1239208e37090de8ebb0e0c1df8823070a4dfc3ae4413882e104a413c017003a45e2209c38708260e243048027104e13941df90be904f15942ab86f9063e0cc400082530c35208e1c283830c5e37d240ac3bf070a15140e688151e9a08747da838310463e4a40ac385039a0e0c7c988151f520f347da8f73104e3c940f783bf105a3efa41ac56d0aca157c2ab8021002e003c2b4801d08aa036c06c862d09ee09c4a17482d8aae157c2f586d1070a0e0c7c9803924be1b947dd8fbd05b242ba40ac3bf070a2052413c3bf0a8a0e141c18f93039a087c7da8823879a3ea440acdd11b9e1d763ae84548fc30e141c1905b1e4d07360078017039a1512379c6f30fb73e541e18fc28de70f1c1e08f9c8a8b0efc2a286f28f77148c27247678cde0e0c1c48d2c8a8b151422a44378a4610da2a2c383070a367c2a286f30ebb0e1c1c4875c8de70e141c186f31ca2394c1e08e548de70e141c187e1070a0e0c7ca83c51f5115161c2838326de33921fcc53120d2518a0dfc50f06c25472070c4f7266900b61fc86f3070a0e0c01687670a8a0382016c385070600b40df4767870a0e1c1c18389104e232c3aec53d0a72139231ac63524b11bce1fc8767089e1d7437947678fb61d743dd881507f20e147d483c51caa0f0c7e1821f1e4e00e47ba821d0706232c0f787670da21b9c0ae9600902b0e0c41a84b68fb70e0c3ae8f95070a0e0c7c987bb0eba0fe41e383c903de0efc2af8557070a0e0c4658e511f3a087c10e8f6f20b63d242f587a787061b4437380251f463e9415682d90f4d1eee1fc83bf002e003c047875d07f21eec72a83850fb60f0472947db870639423ddc75d07f20e141c187bb0fb6203c25b87e1879e0f247c947db870620b23ddc3f900fe234a3c2c7e11d511d76ab883f8862b06840d183148e8f0a2c4b143f987f2211c38fc7bb12d916b6065924c8a8b1504701446d8fb60fe44234437870a0e249b543f9904613cc21b83f90706203c3c4901308da3aa4698901b1a020414054864b0c1232544c944378a66141c28785090a160e141c488ae87f3) (ReplayFast.packedGroup 6 0x1be47b4856f0b7221e42b2887f0aca0cc419385b904fa1bf437f884b0ada10ec2e5841104861f04563443b8b720cc4193827d0df610ea43cc331064e475413e86fb1b3e10ee21d8dfa9097003c9bb884a904f1be449d8e048777003c00086ff0dfa0c7c19682cb2b361b9c1dd856f0b7208842f943bb8ac2571a0f8cdf51c0a135c193832d09ba05740af8879007647841748827095e0eec0f8488b8dce547a0f8c0011a8635a46e88d531b1638040f891bc90f3000418f8e050dfe0cc427084cf0df21bec26e825310fe21e2440c001110235946ba82af1a7922066a282ad056234fa43fc5870c3521e621484270b1601041d08541292e121243bc5b9043a51ca0f8c20503e235ea425c5df235120b60008d770556351a413c6e50ad11d9e0008d69048a382c317475d8002080c1078d608de7339c1e98de08b9b09146fc424790ee379a121c0010486091c6b84243848a090c684456580020cc418f8253083a1592123c24719ed15b60008cd919ae33b4675824504ca2c9a21dc43b173515a637e86fb290d157e56e8adf05fa2b9a21ad2f917aa2f6a209c44d20050e261ae833b09da56fc0bb4383801e096412a809b21150c26007836b045e0a64812940f02da5744a898023286a553214bc32906360b2211dc38d0bdd0736007859326c50426007884b2705038600795312755003e00788bb12b60d7407089a7255a260a04ac105200100b6951900b21b1008619b95da803b113c25b401789263efa007c00f01c2269a007c0950a5620b40e6802d001e1d9c4e2400f805a1be40b4809509fa40bc29281cd12b60074276852b105a005c2b6855f0042003c2b4835f1bd21d9c6e5880d0d8a26142e6900925460db40a082ed12160ca4a838280805b07344ad801d005a0254295882d03260e0c4e3888b109a151408489210602237a0e6c95b003a00b419d84ed012a14ac4168827101a20648048769039a271c46095b72afe0db40a0868d24a224820e6c95b003a13b404a852b105a209c407878920020414379401d812a14ac416819302d2256c44f801d113633c444e86f909fa40bc29288910e8e1d74440401d8326025400e8767113904260b78767086a073204ac95b0326065c209838913820d7c4d3888f1bd2372c40688190d1a40243b4809504760db40a0925111020cdc1bb8301051621e4979887e812b064c0cb8413071227044d3888f1bd220348048109012a266a084c8a912b6005c456906b05160a44479890301fa233a04ac193032e104c1c489c1134e223c4ad835f1b961a5c6f4880d2012427c45488cd10321da43b8880f0f120cec0bb9001258e1bdc22c952f02124ce42fd809512b60cec0b1906b05160a4418487bf0eb20a5c3e148a38676197a209c1970326228c00b90df08261d42466c68f25c1209e413853091931d3c085484d89da37a486a8770905b005c86f882d114613f43a847358a3e1cd23b8c33b1099082e1058770918b0dbc39d48c1938e4a2c49f48b5a8ca07d41078f64915f3c6c102820903e23d12456c9951316427c49748a98a1a14244d048278a1a209a418c57d106111061b38623019a11023b0c7610e1121de00095a08acb0cc42b245cd8b9a24c44e2869f1339212610381f10412390a413c50b13111cc61b190cc8da71cc43698ffb0daa3e2a369c6d30db23e42398cf8f1ffe1b5c7fc45cd92621a4434a89a08acb000412a43f9820a02a40b940178aca157c31680170b9a0fe44de45cd802e038420945578686091c0bb44138336140441640178aca157c00b862c870b0004198831f04a9005e070801711461cb42e68750802f038437d8413070a0e0c22a88770a46149c39888271da23efc7d38ff70aae3f949b0815d02be02347c48f151dde005c8a3455788260fa40748e628827228c209838507060fb42af8557070a0e0c42483ea802f157c010801705aa07ac0ac96029147104c21a895b0522236a447c4ed09d2223a44cc73f021511b61ae92ac839b07342364893a1aa0dda416c1691059222e44d802d138522161ba828281030824040446d911611b44b7487782ce140c8174873a01a5042423c001244d20fe1b6933e906b13ec0928488905b1beca564389870a0e2440548218caa40b23aec1250eb911c6a9792c308e1205608f8ca28fef40749a6474786be1d1a3f0c35302fd1eae0e282ce8f4f19c41a682cc8ebb0e0c1c4867d09fa12223a3c3372af655fa379c383071213f424145cd8df2059c282902e89ff40d40ba4437836a0b3a1c3c35f1b95007600e895a8477221444f909f1121007600e891d0476173411d8435067a00b421b88790602549c1bb934d110a0d7c43b8111113d08ee07081cd07060e244b4802d070e222c27f84eb0476259431ac80f202645c22e6c33d003a10dc2e684eb070e0e0c1c4843509fe18d446888cf0a121a2e3b091708c6b0cf4180934d032622ea2e6c0e1039a25a448a843511a60c04a938377269a24cc1af88b5022226ba21bc01d01c20e0c1c487cb20260fe421b891509fe45c44c6443787f21f3c3e387cb202600741c3838909d6518c325868b0a6214244c5917112250fe60168898803b0e1c01680e107f2224c44884eb0a1200743e787c70a6100761fc802d039a222c21a8879067a007417d952687f307340c983f9115a10d445143f9870e0fe421b835d09d6))) (q (q (ReplayFast.packedGroup 6 0x6c05f88e7015e39a217bd1e51e4905c648c874509f2069c0b8887505ee0c5c02887171162192c45582f5114e25bc459835788b211c217bc8ab05ea0c0445388a10356069c174815d26ed05c648c874506ae05c428f88d105061ce417b88c30e4e253c17a835d12e11c9e3a288d10ab2069c0d287930f1224b433789692abe4fbc0af88e082e30d5c48c87450216069c0d488bf1282146c1b48883110e239c492833f015e05c43c3900d2012540c9268aaf05b6030439388fe9107250419b82f511ca220c05781710f0e40342d6892882e324b40b8810512d125064b082f512810bde17b8301124922fe0d381ab05d205749bb800d003602fc0d381a5129652cc45f494b8ac2156400a801b0bde0364229893e86af24643a2831700a20d5c4bb857f12f6252ca27894492f7005400d80d90e8a159c2b081a70c5a09fc085957692ef1d1418b80510ad6007c4bb846709f241c419286f90a72100c272494f929e24924bbc745062e01440d3896f125a1e1c8068976925b252c17a88832a5e24b24a5c8872a5e252a4bbc1a712de0d5c4b882f5277625124b8d3bb125125be0a490bc92db19bc80b49698e8a13e4652866f090e121420795f092cf148c61549658e9e41c24b1c6e50bd9256e33e92349287075c858493f9c36384c71380ef1cd524ee2268b5492733e0436a8fe892670a042bc827a92631134550492f850253943e0492799c6061a491c29925c9248627a839520f6136c241491d843251ca48ac51108960e942214913867621a443787890f3205dc072924c846f08dcaec48fd922606646148c0309d623f461749139806064c54481991852219460b4911851e2cf2487c38b08e524362c490768f2316b43c8841292171424454414d88c6053425749038d7a1adc02b49018a1e504247ec28b051e2e1c59e88fb8c324dd2345c50d09d21a2a0e6c22f04f641140e6825289ff0cec27f877091e713e428e8543194a19bc207929c91db1e248098ea9204e1c1a471c51f09f21ce40f8873a90a3194c181885088e313c408684708c8b16d4322805691c316d49bc48df8112021401148dd8e2e13242688739208e172a46dc4c92a2d15d62ad82990aba15442ba48d3859e487c64a45fd86a2408c38a90710c1e015a0f8c5bb20e217f40f848d18d5e4172467c22f1baa415a460c5b322fd22ee03983b6915b17f42de8056915313a429840939d52024c698489f865a1be418f800105921a2244ec51d23911b1636591ff0d89003e00795729137003c7264891801e50c2447c00f27cd222e0078bb49103003c6664879801e31ea0a8c00f02a1215e007958a90a7003c8e3484b801e4842416c00f29b1209e00793aa904b003ca9c47c1801e4fd23bdc00f11c51d9e00792088ec3003c9fc46f3801e517a317c00f274d17360078d7c8b97003c6944579801e4d8a2bac00f260d15be00792ca82a7003c0a9456d801e42222b2c00f2665133e00792c88953003c8ee43bb801e215a128c00f2219092600790fe844b003c86b41f1801e434202bc00f0add008e007802280ab01b48e140438af24294872403d89d614343b0403180864982015c057007a00ac0f8800109c2135c26784dd1ad2368c2bc820d00aa3744112912d104a1e748728d4323b637f42b69259035e00c4681841d0b99015e01e802b03e236ec84880011ad2368c10685790dfa1be46e88225247a44b4153856d104a1f5c3ce805700be11a4344858f0b99089637e84d70df61374368885304a10156848802a807b07c40158da3007a192c2b280010aea35a4106856d212237442d18ed31ba20f1c0008d690ece06ba01ecda31bfa00f4848862e807b003c0008d69041a15e40d386ff0dfa16548ed856f1a8616742e190e504a23b4a015c1f10b92000402a803d044a172c3798d8b1b4600ac67380010662138418f84d7099e0cb426e83d11ad237f46dd91db081e10441648d431bf2096c68182ab04922aea015c0010b9208946738001065a0c7c32582cb00aa0f2c6b48dd1005615b492c83bb0f3612a4319918b1aa5172e0f885c9000200f41128055160915967818da288ef1da421dc2f52a4d091e2d291368487135c37d84dd0b9500f60f885c91c0a000402a8223007a2c140208327065a057417480010b92088c02a84d709ba090c3bd8247095a01b40474247865a010419382e90dfa133c37d84dd0d9e154421d42438b92094412186ed162d090e26e84d7095e15942e480010dfe0c7c37c832d23b6539c16491d91b4611dc1218411048e173486144778df62af45668ac515761a7c416403d864e0cb470281f102ba0ba400085c90446015437f8331063e1be401e877b08ee18bc7488cf504a6539c1218ac68ef7135c37d84dd0dc2172e608877a88ef1bec5848327065a0ba457584d709ba12bc6ae8b02807b0c9c19681f102ba0ba400085c90446015418f84cf0df213741658481007a2bac23b8da91b2a0b5c6ac403d800207c42e4822300aa18bc03685cb007a023a2e5c001065a0c7c165888115c915b62e58da28877475c1d043bb865a0c9c1758da31b1638040f9935c83e337d40f886f90dfa38141dd888b00021bfc198831f104e212c21d858704aa00042b68da31ad2173455d85cb855a37f22b6c0010f8233741028cd688771bf437f884b087615842f7443b801e1bf437f884b23aa) (ReplayFast.packedGroup 6 0x4cb25d0c33d26991ece4dd895903322e8444b835d0dea05941c0837f09e6131c3d987870f2656a40728188974314644c0401589ee00525ccc6c1096122360cc888c972b0dec1c0865109de43e46ad4b858a3e1d0c2a144998d2a0d840998498911306644444b158a4a4ad2589cb13019a03245504b139746032c53b4b0995fa0a245ca424ba97647420c8c7c1032104a69d681290696538412582c883ff3e2c73281ff1ec92c0e1b581d704fa0ca416f4b0181964c840c2444195be12ec2204af786fe0e043d94aef86d64bfa2edc4fb281a406c082886128f6176a575c60d00ad2b9e27c871a95c356d4a4947618bbe06d480287611ae608cc33280568d9b13e420790710e260c5c1a685950d9a49da56fc367089a188c8664adda53634c2562d2250cee498a556d03d0e992a6e0f98ef494e70124aa44a718e861cd252fc5b50dca17aa46bc58f0bfe015a006c00d11ad238e00688e291bf003446f48ad801a22b2481c00d120507c600681f08bfb00342fe41a7801a069a2bac00d0ae90c260068308870700341c140e1801a0382019c00d0065003e006800e942f00347b4489b801a226a4e3c00d21e5222e006888a9103003444049c5801a3d9a43cc00d10f10546006815090af003442b4853801a214a425c00d109524960068924905b00344164827801a209a412c00d10491f0600687c08de70034379462f801a18ba494c00d1251172e00685ca8adf00342b749c3801a4dea0a9c00d02a515b6006856c8acb00342b244cf801a133a1ddc00d0775205e0068816844b00341124057801a015a011c00d00452706030915a8d5300d435448a18a3a4202006c00d114126f635693ae801b08f400649b9869a1a1a4dbce391e8e3c840fa8e4e936707cc7b249af9f163d1c0fb8f20916b22d4a328f1d04063cd24d4d0d50825269e3298f38934713ac20949a1a52a5752175c37305d526760dc92b693372bdc52b81bf15d12656280871a932701ac01f8597108d263e14f92f6916301e44584043841a010a354c0fb24350a8635482a105d9009637580250de1262e27e898a931b0d4cad8498b8b12161c389498981f60b6c09b4985827612a2040c0811e4d260e29186ad0e7e0dcc39c497b860606a24bbc10d09fd08ae19b822a913f1bf444f48b386c222ca466c50d11990e4e01b839292e7000466a49718002493a458c0012451191627a88b0835706ac322496d89fa25b20a6c525029925a627a929c92c31404aeb49578b12343a198c3230661253e0009230929723f450b48d18e8623424a2c611274525060008cd6926b00046b7492d868e555a494c6f928a5215e37c8856924b170c9ea49198a22506a43cc879021508ae17a822a920b0d2ca82482d86d620b247fc6fb28a923de090949e91e70caca4248ef8a22505a3b0c58728e10cc6198876091c7148c86482371205235e29189030e7122f61508648912b113c58248938e7e01422b3c44d1615158657c828f158d15663378353023e434c2438415883a1f82134c4eb09d22c3c27689eb023e2bf4651828f159506a64498530834f1d0447141a58df232f2006c957001a23da00fc3730669003614881a904d226e444a81a511de24642b3800d0ac215640d381a511ae268c49a801f0829159e19d8566916f0d7c06b41a9835206941a780bd04a5229e286932490eb13c4086830309fd15ae274853285d7147c39d426990ea2282120c34705f60dda00fc1a712de069c0d5801f0d5e0dbc175401f914e225427689190676007c5568241117a09a41bb95210f2656f2134c8bd155a007c276833b034a1f243e587cf201a1e2480987c703123a5429980c1088e478a120c919112a229c00f8871155a1bd419d8163034e06a40d581a52b6e1c9434688b70f921f2c8068789202654848008d311d2a230c68082a901521f0c12082eb05de15ac78b8317025e094c134853714bd22de43895b70d1a0cec0d383772a420bbc3c9812f0a6e22da453c1a70356361243dc64b114d0a0e97a854282e31d0c141400d801a26e40b888948e4f26b43c94171914223cc4d9872706ba05c2393c33b27ba22fc4c7864b10f6049439348f393660c1447948ef869223ba479c8d70ac215640d381a508291c9e0d581a5234d003644a89b9001a23bc1a4872691df06ac0d282cb85961f7c16448e983ee3362473c2f511cb0cf49d087068fef13ac19e83030fee1fb2470d06929a5230e2759462917f52fc1bb48b3826652a2458c51d0a8522ae2758530914f0414af448a58a1a1c92158ced51e220ac477947e18a0a1f82450c72712ad221e0fe8e3691070f34923487b923226cc32989b890eb18641a895a685c714741714727851e23da2b5c1a70356444a006c00d1372255c0cc8919051e0a2c14888d70682069c0d581a526ee057447b8905112a448c49a856785ea26b4a944171832e22da00fc35d06be22f200dc5e90dd900360cc800c802b114c2a1400d8e8a065c00688ab02160a3c452400d802a006c3a2819701b224640b88727001a042c05f8567003e0a3c43d4567802a006c3a2819701b2159c2b08559034e06a42b581ab00a232944b4956b062e056c17488f30d9e147c39d89330c61007e006801f025a21d4065897311d204340578e7090eb39a474b80af021a23ba393c1970e8a005400d80d9128a032c0858887001a)) (q (ReplayFast.packedGroup 6 0x251402b4c278b96577a608c22f2a3526d64da8cb2816f02dc01149b5976626d46298a3d18222d949948c90982313041a884ed1922104c40787890c32302e27695a9015241125b4c0fb16d12ece5d98726978b075cab44bb3898223ec4da4b958e7e1c542fe9023104e1aacaef4b69826e00163c0800496cf0a3c5b24add8d4a209a4ddc6150c1e015a15bc64b020a0ada260c4c11971265ea6188a288ef206419b847689831304393c9bb16c91a7665d92a1184d130e2798913221113064da84c312a2065c34e8c53196e2aac1ae8199147a247c27987930e4e404c0da84c08d3b065c4a8823d18a60cf44cb8aab06ba066451e84f315ba32ec0a58913184e442497894230d321a7440f9463167717dc48dc57b12352b761b98743123e0bac93b87930c521e242e5861703722b724a8c95118a525d64ba8b6896230cf4a90934c8987130c6298cb3155613ac4328c9095ef188430f8980937f54843b844c3936a26ec5b2819318a60a446598a3d1622130c19e880f1032412c3b483190692510c5f68c272a42549a4ddc28f18a526d65d9828b18a526b619f8176933f1824a1c4991873e121a4c3c14102221abc979498191f246224bcc78921dd25d65b386911675153ea458792845b08b42a74217842e53da4afc4ef103d0f5e1c583d692a30a4458849478dfa42da495c14b184d247e64893bb1555246e30588f9905e153a472c62f1b6122e61a4825882a711141d0409382a6024a083c153020d00160a980048007054c001454f82a6153a3a9c1530ea51d6e0a9875a8eab054c3aa489781e6522a42ec4f708a62e123bbd24d01ef1ddc07b48018a823e9a3f8c28b17651b1652086c48edf509c5e28c490549176e22384cc8aaf113422043898712039407993d88987268c64844c18fda2fb20d3c351034d125e26184c10f8632d415a44458016119a165c349036a0a641654381836a26b21bfc10b238a40f21bed29920d222a21bdc76f256d0b7e14c82de862713cc3c388590aae3402187c5c119a9054e24b89b506f626fc45c88970bb613b40b1838106fe054c90785310dea0c4c187880d12be261c0d48445123e267a0a9c37b137e22e444b85db09da142c57b8987128e0d1c5ca897510ba24ac32f82fd06b21f2c3e792b111ca3cf43c487c70c12192c0548ea9096e04142238c95216a0e741cf83fb07fa240c0a9437b86f6225c2ed903d13024ca447c437b917226fc1ba88970bb613b41be837f100214c4406837b128e11144a890e1018211343f8437b8c96225c2ed84ed07020dec4008531101e1ff4237837f02c6483c18788190ed20c4cabe891b132120062ed850b128e176c2858509117226fc29386fb02d220044ba897909fa19e40a1845b190a13944ccc3fb120521764df88b90d82055464289749003225c19d85db0c9613b41bd838108de20043fe878f101e05dc2ed80f3096d125e4df88b9092e0dd42ed889706fa0dfc87080c1130230443f8449790ba1a3424b85db1332302c4c8485d9172225c2ed84ed02c636c439f89bb0dea217457bcaf70bb5125e24b89bb001e22e261ec0c10fe1125e61e85db15ee225c1a386f50bb613b40b1838106fe131c24b8787101a21640828d310a66406c38480a9088e192c30492d0987b259c45c4af78a12315245ccc3d1171217657b880f10b900362918317063a1cec99e800c99b3148c22d84fd0df21c4c8388679062e0c74006933b0e75246e33e891a937f33644df4c3d912e176c2768c3d061e143c298880f0f1205dc18980e526a9336644b85db09da058c1c0837f0dee14349074cd781e656a266ad081077a01cc690496b8d621a9c02b4497912e058c1c0837f12d51116288838106fa0dfc83c8803092e04bc690849501821a349d8844499a70cec0998515124d1ae61b786b90e79334623093ec999b17fc8384ccb852a0be44d54cbd8c2a1c6a642c45b0a4e12ba4b3c14312cd31ee0a380b918f3056c3f04c718fc2047434386130b2a50e205cc0b30172008a0f8c72903e124f628784eb06ba39b20a9c153147d247e17e8303127a2f6448f4c698ea236c262ac50b12f130f61c0837f02ca143c9074c2b8df2116c337956f21a5269619e865e92b30dd48704897912e25642edc5db134925664ac819311720d74956898091c313ac47087ec9853192c81e4c11889a2602606c3e71f69302e1c0837d230641b448545db8bb625625fdc3fb00ad25ae75484f323e52226a4785ea90f7404c3c48ea910f6406a2edc5db12d6065c45c888913012f5630e868d0e692f2628e914a978315b4011839f09052ed633e903c929b011c3e848898896222249bc7450215241e3b4958c91130d7444448f18b820b4a444c0cb111123ae346849491b30c9418e81a6911b0dcc0d347b382aa1b0451f44718caa11c22edc7b3032e22e2266c3950bb6192c9ef84cd0c121d7c86e487d85fa4f723d9c7b310fa114c2bf488986fa0dfc28c886d031121f64df87b310fa1d141b48981019625644da802d277649fc483900d0d1a1a443e489372b1a0dac48d89430522236243ec45311e21ecc28d86f702ca0e041bf810b10fa223447584f123e6410a43ec7b311e20664085851b06d21bdc0b293bb0f262bdc2788889051e21f2478c7b3021613e42a1851d09aa134c0cc8bb511e20a3c4a64bb5872a53ac86e815f2b8a) (q (ReplayFast.packedGroup 6 0x259c6508c1d11ce192ca6b44e79932561464442858a4a05a43ed800312da139c274828506a230ac51a428589ce14940b48a3908b6535c6708bd3050a22024b6c0030fb60164517850b0826203440c90790ed210ec4b6894b0d6a0db4a5d81550f9a4664060931b19f211841d183ad26fa19b422189bb00ae0ca430e860692db104c40c87690876142c4b68d35149e286c1af90cd08821ad41b6861d14120a4497f89ea9a6b104c40c87690876203c8099171051634d422d87cd129534d65098a030d6a0554979829113c925b640690791a5d0166001852b03362f7c69984ed0826203c3c495a9200202a408280590967050c4b686190a02042c81e866d0dc244c42588161096650e202ccd3317be13b4209880d20f2142c3ed8d2f17ea01645fb4d2f92b20304697405980b20a442f48ae49a67000c5074d2f82861ab49d78d2d896234ae30e83a3088534a62768388951f2a3c53d952f13a1349e27584ed144d348e27684e914411f6e001852b0fb6066a65aca8f0f2230fa51fca3f17a71ac465a4b7f98a22f4ca978a2894eb29d42208b7e9a2b136cac14bf997f232c4a978a4e9213407c0b047db8a5631ac68a8455028605a47e6874f0ea24c4c4ac8aa706a2347c35b86bd0d82127c26589bb12fa3ea438d942724be205c3ed89089a3f050c292913111e212b268acc6b0a56115468f8d151f99347e295845518d6347c0a18d230215347e2958d1f0e9a3f32691d03d0c321404556931b2b06109c05d87d0910b1cfc4424c6b889a113c63548cb9f8201044654d1f8d5a25649d79275031612c268dc6d52b6d0e6e1cd83ee9a2b259c0a1874d06a22b7a688c52b0006066a686c3172445342e0b5944c955b1ab43708aac9a0f0c5c1294cbd866e54bc17a952a8cdb0d443368cbc921324247ba4c798d5a2a9a5bdcb7b18e302d4011498d9ea20b5c7ba401f8df608bc00f417b86ba574a08dce4903f63d0205bc5510aaa154c15290e88163143c9e64003816e263400186ad096202c403681610006263435684b1016201cc036811b0a5611540bd893e869f3a2c72d80e31d89046e4c680030d5a50fc05880b782b6328a058c1930d5a148c37d834f02ce33e4257931b016e118423180b102fe046c0118251014e345c06e873d066a09dc4b79278954f12c49d792751a41263640a898c85470a8c97b498d9a0e26340a3813d016231e24c6cd071a1a000c05e8523131a12bc2308c712079263655386b70d7a240c4dd898d0b2e342a687ce5501de3a22686cd070a0a02dc0a3811d00063434a0284b09a1b141405b81470022280408e8523069e1adc35e81f11376226c119860709b6058425688df2509342e35b86bd1376095a553c60f24ca26324a8c951154d1cee9cb873a9a130a2c5db4d078a561d4405e8ca302be213a0abc157029e008a2a4c5491cc50bce90b82f29a075724848896e99ff0d7c4069421103133f6a31864b0e3d02de1a7811d140202da67cc4cb247133de303805699eb0ca496c42f385320bca679c6170c22015a5bdcb7b0045085e10b81fe99df19c481e42bb80020aea5bfcb9325162dfa676c5dd0bc6015a0c8c371032133ae23084ae95bf28fc56f90d299cf104c6234ce39cba3b1c0718e8c99c34cf44a24cb588b622044b58ba9873a57ba5bdc25123392b7e30a860f12d519262308648800750a40014aab85162ea253acc4325162ff2430c29114b114de1179031004251a429b47f3829248ea010c1b501064c22001c0030042205427484eb1962314414588fb17610086001802118bd19061458bba819303248b840218042000c4328c9a81932164430900d0f8e24f2010c00303262ad2001c815000613a42758641196a064c651815f017a338406e8aab00422f742ab8b7a80430c0c73f4003902a190465a848d06be14340c98ca302be00843c880030fe629d40648b7894eb0cdc4bd47f385162e92001c791017a143429588fb0e9e000c64c833d0fee0df45ee40218fe600841458a748fe723ec49884b7101e2ac455987f314fd29be1af95d325162f0a21dc337087500862268adf14f200845374641902a1902495c14712552a06aa388588c832a0427384eb09d2328c0ad864119c323ec6544641817a14ac670810b0c3240f406f86610cda1b844a2931b0962015c320842699c332342ab8bae95031b4465a852b091a2a0405e8ca302be338447d874d00071e4464c8d5f000533863c88cdf85162e8a540ccb50326337c5408aa099bf29dc2ab8aa09503113420988190ed22a0205bc17f016302c405b4cb5902a32d465b8cbb89d2312a65bc791188132d60c98a9298a70a7c0d245378162008a206c5a71186207c31d840c8007143cad7853327b220344078819018e404c3b490092212403429b88c3103e2e8431d857b29fe000a5d9d1b922912d9e117825295572eb42ab8c8a950329fc1af90cd0c3a0cdc1bb829105ea296407e88fc947b0a2c53b49b588b613ec6c849518cb61944540492b827a008a064c0c926a9247e14b92b9059d1fc60da903104ae1c349fb4727936a13046298cb515560d7448f900d0f922d9c65b8bb30e4e28f4555810b0e821fc44518cbb125625425b3c74502162d9a66ecca52ad618342b74cd588a60e541f64cb986a6042c81e80bd0c3215049594cb5832e26d2659c75b0f59321638a85ca98ab) (ReplayFast.packedGroup 6 0x4e3402c87b30e9e1d444ac903d0cf6025417c47b380b2000c295844119de1d32398c34920511c7e26593528dbf0494a7646878112013a336caad12d619d41c686f08cb344c42308143096233bc3a686eb0dde19d42db805701be251217cc3750df6050c5538db105f21d42220c4410335193e2e085b507e10e9e044816085f3050c1a493af19f212c4a1f85bd22ca0e9c17c95b8812b1ca404a45c988b612ac03b914a85530aa4273c0030a56066c02c84fb08b605a42928ce108b604940a19131210646ac0198b14897b0a2c1488ad489774d1404692848553000c29582a903350e0625e88a8855312cc1c082a909760a2c226852b0b921d3c08584e7176e10345dc45c987020aa419d84ed0976104c40c8769051601645ec8d090cbe2e1a1c0c2a909da12ec209880f00b20a2c1488ad519de0e02273cbaf176233c45d644bb99be12ce14a805887030e045dc44978b6e12c2220c95922d2312435693af028631e4258943f0b7a036c1289165013622e217cc2bd222d0ade81e867b0cd20e22154c0030a56066c02c8003045a0a561b8822f1402050c87087c1024251dc0b0422d851628120aac501113502564a2890280b31f6c116809500b205542768413101e1e242e4930080b30164620422d812a0164001822d1882142c226829509da104c406880f201a41e43c4952f151e32d40658a4318a21dac5ff8523025e0a1214ac50b089a28844e884e901961e4420980b10ed628a44068361025e148c83c8285142108b604a80590a561494620844d0a1608b40aa84ed067e104c406880f20f21e243db90132a5e05dc62680a92072050c627903d0c322324325895901820a145ff829505f254dc15a422d8006016404a8c410a16113411e852b02aa058c276833f0826203440790790f12404c980952f02ee04144a480a9015634bc2598b7f189e1104383864b0c9e1964154822d17fe1ad438f422d8dee0d8c39887c30c3e1884116415580060164511409597a2016600187db00b205542268a2f092e139c25d8303012a1e2c3c487b90f96574c18894d7056e53b22e4c10529d9139e22684bb0606139c3c487cb2ba60c444d58c8889cf54bc64444bb889a325a24bc37702ab000c295815503350e2641388e282ab1f6c1c484ed02aa104c407878920020414a76838909da0554209880f10321da402c852b092e12ec46487892a5e404c27685c909ce40e465845c98f1254bc65689bf195d12ee276841310321da421d880f0f1254bc0a1880d20f2142c292895901820a146104497871213b40aa8413101e1e24809880d20120164001852b092e2324295874b0d0a2fcc25d929717f2213468d8ff489772fac6788be8892f0e242768155082620643b4880d20f2142c292805912b203045f988a302862f1c142c6c11a5a4fea0aac3890a4a05a402c87db0a5612ec0aa849708b619b424b84ed0dbe139c1428ca0892f13b424b84e70f9a323a273c50d1b12563224bc4ed1916327c453952e82ab139c2e484e706a212ec1c4852500b21f6c24b81550d824fec25784b119f211841d689bb0e3649943438631133a304224bc7b3092e30543e6c8672a5d125e1818351067613b41ac829511463cf43e487cb0f9e02a43db87c70c3240f4299864b092d1ece6458cbd1831139e29584bb071213b402c87db09ce1ecc36f82851836228c3e58789012b0254a7646df850a3272273c4e70dbe1d4486d46df8dbe32346658c1a8dbf561432988e71829139e6459585193912ee1c484ed00b22f8425d8be50a1a56bc299828b05221874406881916f22b8c804876901fa29ba25dc05917c20e2429287db09762f8c27385c988b61722273c35117c212dc40788190f121da44518bc30c3240f49fd932f24ca302c31844bb881a0a145ee440d91aa4a5a1c4c52502d201643ed80030a560e24699840d08b6139c25d866d8df20d4427e84e5101644c42e0874f199a24a225dc45b0a16202c89883a30b821a3433694bb01821b7c25d84eb087a292c52789070fe91b7e209880d101e402480995b7149e1fb4526466daaca535a273c40d08b6139c2e4c8792261139e2958003081a1ecc22d8d330712142c02c84e70ea2256406090df1a56202a273c7f50eca1da4409843b1346286a206c059071234cc3ed8003146a13a4209881110321d8c3b4843b148a252c18186552ba60a4436f835b13ce17249d28a048713000c51740598fb6000c02c844d081a28bc27683891261103622684470a5628bc2768377081a1f3430c810b207a3224556864b2a5e04340a1913126361e2c22b95830ffe243a206c377089a111c27384cd19310dde2268bde80b3000c295805903350a16a6b87df29d9016602c87db00060a1427683770f9a103433684128f9b0d440a18ade881b13b4206850d0a6619b640787892b5240040548105096510364428c8f2a5e1e243e5843b183a1ad41b694bb02aa1f348cc931b19f211841d6896f26fa19b402b89bb0652472c303437789da1034209880f0f12400408294ed09da104c40787892002041440c8769087654bc809880d20f2142c19b852b028634bc4b6835f06ee05841489521011a2c3a4b6cc2517f21ad467e440d89da1b44246896d0a1a0d7c866853305162034407881920121e2480987692b6e4004a97843b020a1034a768c8c92db13b4273845b0f9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ba69ec677197e578c37886eb053a548a60dc33d1835183e1ba860e930317dc4c04c1d8826307269dc33104f92f0627d8bc09a6f080c7514d35827648aa699c60928252fee21290b5073a2fea697c00b000e0562696d279023e34ae1aa83349a37573c72a4d11a33e465c3444cdd8b76015a669c6c92aca170458a4cd189fa334a0efc1df239909263018248984f32f484d429f853e0454962497789e225da5d4d3672b66209a4b2ccb50449224e1a695e112c912262808299091256e49f58d11128512261a683730cf6122239bc68d0fe51ba639f9563112619bc6528319062e433c30685cb00ae1cdc2d986e891c7558c66e438991c618343098389120619a466848e38a0256e49c481550cf618ac471472d8cf22ea2244c6691096209c858823703c615920f8c9610a021be4314862b03e2209c445822508ba4444396899509120cac20c484b8a0207c411b862e8cc30dcc39f9563184e212c18c8661104e08dc02b46618e7e19848674c278ab618ac6134d118c1a184c31746b786e6148c35b873d0c5618a40aa85650c2633441c446b786a6141435b86bd03e20e2411b8cfd8c260552024c3530a0a4bb40244cf586520a744994b95846a214a4d5c9ab0be51dee39f8b9489a30d441178255208a0dcc37d940f0386173431586290ef6134444d4c0d896233e4456907086df0dbc8589251181a1cf25f4c1130242008a5cac373172a132497d87390c522fa2624c45b1891338e4818cd097d70bf45f541a388b211c20d0c1a103461f0a4d0c65306822682670c1c100450de61af837925813336288930291db13d424247ed868e23b23efc1b520621fb43ef82968fe333341da43f98fe20fe44434cdf85ea2faa4cbc691132d334e1a8871b2a02546a30ac3510c2a162438d4ccd917632f2629c22f06d6314a65ec5bd212209fa65ac3f30b6e0fb2168c58d05a1024e07d80929943194c18188be99271d0c9824c8f8d5a29c2645c12f17912c06275881e85e711345804151853205441a482f2990b08d4011488386a2220a569c37502d20d4414c8151284e0b44642867d15a5220e14c942719091c5614c82f28c1f0d2437d873f0ce2360438a860f1105321614c836f19090bce809878927b505460da86fb06924dc4118836f053205a4a1381c3038218bc0a893af05e63482642d26f0aca1afc0ef90b098f708d46154c6386520c6c16646f38a12142c64943338de60ccc1844b999732197a624c4fd26823362615c36b2205306e19c8b76982b0cf419d89da9823342c0114bdba5264a2a133cc752a5e2f6a132c34506f9098e131826704ca3aaa606c5bf2805302e9518a2e97f328bc50286231491098e7ab82631d852fae1b08cd296ff00dc8d142c196ce2dfa11dc23b0be50aee16082ba97d31cfc6424be3869233d25eec3dd18192f0e09e8c7a82530ca409449938b0e415210cc219132507b619b81ec9763000c3934baf845e36f2486c6e3121922c692488b092870dac4a1457586d615d246ec06f22f90e4e2c0839291071cfc46e45778aee220a45fc33b117d249e1ae892684830d64120492f86e224ba178c20d05e10c261a4830897331e349454a8d8a16143c5464287850e2d2a5bfcb91050e2d225bcd4990cea015a1ffc3ff2b492d9e1458ae3851e2c9a024c1c9009201143f047bb925601cc25642a985521eea56fc80f12f3404c4bc4aad8b6e12aa554ccfb1fc1139e2738f4703f6393a273c21109cd2a9e7a98f26951f3ba41008ed892f34af44bc475b8eb618c253ac215040e3cd2537c4110b3526fe22a8c6b1f99091e1008246936705740af92f716f51b1e36384b0935f3f5c746922d1f9d26ae4a485ec8eb708cc9fe40c7818e030c3ad498f855a3b6a4bec655155125be0a48b988f771bec3dd496d86c202c24adc5872a7d25261d685b5096124a6194810304a1247e29193fa921f0fc41f6858b10b5241e23084188beb15542fa48d5a87257ba45ec6c305dd1b1e23086c6914f01a403692b48d6311843584887836a247a43cd091250a0bba0a7c14f131d1ac635d88bc8cb3104412b411b8236084432c423b8d6208ea10bc9af10f208041068f1c83ff07fc10b8e4f04063d1a43cc9b31e69219e92e84aa909b2acc68089d6852b0a5453b480b89be0aa23fac5550aba17ba0e6d253096106de1178b67039a46740db946d00451fb60da93f7206119b64438e3281d303a471680ef1cdd03a607480e51c4119660fc8e3e89cf07e472244b39c8207e472542f988aa31ac67142b784b2164c12942a989ba25f419a42959542155c55a41ed86820cfc513400389ce000a02cc6511449000e001852b033612cc15487cd00b2280415b810b0a56000c154819b052a0d2425b8e05101a40240f682f914ea4dc41b694bb286a45a412841ed856e14ac00182a90336050c14a810b1e2a436c0f68f631f120b5c5ff8c051422103460344419722240454942f998a228a4631840d18c90a5617c829500b10be6295800300b2110406f8945033619b432c4295800614ac14a819a856f0adc17c47db8a4a050c0c842f98a561d3c02c874d0ce21be417c8d110a4a0dc4a0781432816064215bc7db05f214ac3a882b700b11f6e02c82f922de526441381c3045e0d2430b82548f9f13f44ad404f8732013a3e6c44d18811ece1f5804107e10be6001852b0336) (ReplayFast.packedGroup 6 0x154c306805708aa063e04689fc80f73034295874f0fde0d3437c837102d214042a987190e2e1834334805705b6111c635856700f6034c06a818f17d2111420584070b3a0cd444782bd0d0d1676194826d29fa139a03dc37117b633d4499823500f604fc4298ccd0f650b6e295874f069a140438b86690e32303439385090d921fbc0b48c2501a603540c7818b17d211141fa84031efa37c46f78f091fb60b6c248859d241e13a45094445869a1be447984e5088a537a612c52b0e9e0d3428087170cd2154c38c860d00ae30341b88bdb19ea24cc11a8c2500f701ec9398d7280f7057c03d8be89ae714ac3a794fb01d130962a9834d0e320dc467a815b02ba49cc0744c0d8a4a050c50081910242303460cc08702c130362928a0102860644090852b0e9e0d3428085530e321c5c30686690aca30641b8909902863034a5b84b0981b09f42dd8c0c98330ca4a7d816092eb16744ba8a1c8b3b2cd4347859c966b2cfc9948c1884cb30941328b42868728441a18b349ae3076c02b421583fa08547b194731cc5079610482151e6649f4731407b83ca01ea6b7d06f28e6170c2584cfd96e22cf49988b6c8aa715442a98cfc9a8b14d4316496d965625b447e4af58d1e2bd2379c50d0de5046608c87c0844f19d46a241d983b2089a6a2cd45104e437a6b6c3c91f6935ae33287669ad3398471884931ca5359e26592ce84e30dc40b480d301aa09c4447482da2ba20b253aca752929359613f827b0b660cc218dc3290636542a00bc0171e2935868fe86ea9a8b19d433286e11a89357e0de8826990b533c64283292a15321664294ce93e7203c6a589f29abb3c142498fa89ab302fc2144343868613b40ba4d578a560efc22795f49aab17842f380569a9f0dc40b48d4f21bd2f6e83f8bdb04fd353e6d882710c561b126a5c80f0f12203480484ed262a34c45a0909f16ed3526194829d104e09f26a3c37102d245742b282cc93fb076c2f0822693f7556c9d749f3a0261e246a395cb13e627ec99889fc9a8f57346774d45904e4eba691c277288e4f3a666d203091609fa646c1db20291b1e36384ac97b709ec828904f0b7a0cc25dfc23523392ef680d88c3145104ae22d812a974f29245b8932919352e3609994a2971715542a886ce970729240168a2e96cf4a944344adf86922b7a5a2cc43188a30fc1328b4493ab13b427489d4965713ac2748ca896530d2c33889950c2618344b5949900ae2f0c24b86ec964b13b42748a34964713ac2748c8c96432b6c5be4ad986922b62584c12102c12b6e05690c128520b0256cc4eb15be14c2049c05b012605d256bc8651749280e27684e914050fe60a486c305de171425840ad87f202b45c843f987f202b45e842a58c8e0a923b7c6fb02d24edc119876e95734ca45f24a0b9f4e3f94799923d1f7d27fe1d28fa8910f0c3c8fb93ae87f30b0405683f913fd183e1a4888687f30fe455c852b0c1e1b445da8a0a8c1f2b5c3078c5a95af0fe40c98ab90e4e14242958a0b0f9a288c276853315ae203a505c3490ea2282a56bc1250cee4a9421b8b0887f32ae43938ad70da20d240c98a0b0da214ac3a88d230692288c682880f0f120a241fc8af895af316c55c87270326183caca8a2315ae104c40792a518b92b5e6228c3f254a2b4e407890a91d70e9448a88ef0c3a131447593ae959f32541d2838b07a92ae600182c0933f34c468080a9133d28b6516906b16a5282e1ba816921be36c49cb85bb04661b12311c6231881282684f8c0293ff02b44ff459d8a1241ac2ce49ff91a6317a4f7c3a511de13148c1498da0d62cd24bcc98d1e0925d63478a188233062c08c48d38aae31021b3c36725822912464d0130f120d1c6988ea90e1202a4082860911a5220ea408c968edb0d2469e471585fa2f6a2cec6d112ea1a545a144c19fee3e2436b8fe48463140430c889282a308c48ce40ad85162df4145897902a22d9c5db81930982281420684b710321da4148880f0ffa1e24406837502d213b480095a91146041405480ad0e2a13b40b1852706ea2ec411e852b0a0240f430c864b0cfa220c22c846f071610a498883f507f60efc66685650eda1674a47923315aa06d46b6488395a62e0a38acad111062e02260c52b119110362268ba282a30a2c4bc8a0b032610345d887150a120d24260833d06fa22ac407881920261da446182910cbe192c0a88a032bc627fa0a8d0131186192c58086090f1213ac0a890012b522b3c08280a925b913061a48a090676341440788190f121da480082910cbe041456c8b8b036a4832206c19313de2b5c275828f164611344d1840d101e204c592878920261fac09295a91602230c14880a90c12192c55c8c9526b20e2c59080ef09760f541d284c095af28245959329174d282e5de8ba51346203c3c490131602230c304864b14160a446b58ad694172ca49958193140d1c5638a819314151c561a48d05101a203c40c90090ed2233414888a3177e2b6c5c681b50e29282e5048cf11415350e3478dca9a8311345174b15851e2d7225dc45b02862c5425d9130995f32bc526904316e933be5b9932b149525e65b38979051633bc5be4d3f949e4cac5bb4979851625e45be4cd7a13e1a7c43492af15c71e2466b497995c6064c1a48bb1177228144bc880f1a0915be1a4816906da0a6441f9425284e)) (q (ReplayFast.packedGroup 6 0x6ae690815b069a4f1ca7781ab042a512c6468564842b04fc09c837102d2214c49282350d8906ae1a6852706e2523c0d58d46841734841a68371190a19ec334882713f5078e295804318d206ec02393c703b634840ad81e304161d4486f88270cd6190c8d5420b83b634840ad813f0a5631a40dd8047278e0dc40b4907728960b3c63188530ea2437c8fb820b12e209ea105c52b137e0fbc1f88411177d078e02181db1a42056c023852b18d206ec9e3837105ce5344631863d104e09fa0edc0d301aa2fa4a7441bb85320504a528d2129d2034c5f441198282448c13b875121bd044ea2486ca80f7209c69d4053853223fa022d32b13d1010e0c9804500f614ac029815f022606ec03d82a7008a0a64a21805302260504891946720fe1b44a52815f03c620fc0b486e104321b8c08c808f077e3e247df8f331fca3bbc2d18042823301047c48f331fca083450541138532510c0af81412246078c41f852b0e96044c167803f24fa11148c6411382be0a640a0912303c620fc0b4852b043218f48d2824b088a0e9c169827700760104247890d08aa31ac46589ae80a701140a0807b02c2044c09087c104ca1522023c14316121112022c11900f60114029804683770b3c8e7874d0de1014e295826527de26fa023c119008a1c5c023815f059e00fc029404780f6046402287170a56011c02993f7059e044c3a68d61125d014e0e2922f17161bb2023c04502420c6c1b8816129d25342022c2a7023201140ed872703de19dc368807b0a56011c0ae8083011a057c04383b700561f44029874d1e2a3efc505849305b5014e33b837102d20b0c84b833522ba08d405f80230206536ca1c40478232011433b807b0a56011c02982290dce17a44df405386e205a400082c3212e0b1c19a8b9502c1011e2958121037653a43a68d571f12398c7998eef1da2014c1058fa70732011c17c41db828611140908c18831f308c84f8cb0808b01ec08c8677147214ac0ed86f3008a19d40e2864b0a62063c10a874d1f123ccc10681f31fca21dc7b14215838a57ac373959c831f203c8098789031e2afc4618aca808b0484003800b001214ac08c81db0de61c9c03d8677147214c44078789008a062ca7488df007e0edc10a82651f123efc78a8f33041a124c7f282dba3be3fda132c52b0e9908560c78abf159a2af466b89dc808b04841b88045007e0a5ca3a4045824205841b88e1d008a0a5ca6841db86e2050c870844502420e9c0b08d1f272a010426584db03b31154211411983b601ec295874b06e20854a2584450e4e1b2437982db286e0494987955128b604640de84b50da60c2c0ec826518d614ca0ecc0230106076225ac21b1ac90b6e51c86f30d921c9c295874b0a62203440790090f120b6c7fa8ff70daa3e22222ca010fb50d0ea1b88530046020c9a24265977e02a4132430b89d613b45254265901a40246a58a4d213e286210ac265024a01ec0ed82150d921c9c325852b0e963fdc7c48eef06860464185815d011a476400b430b80f614ac3a58ed1268a398c4298bbf01520c2c07584b686170c2c4f9434388d206ec1cf8f330b0a3e9a185c80f0f12203480484eb1a4e34fc4668cee84cb01ec0ed82150de61b24393864b0a561d2c51c8531101a203c804878920260b6c7fb868f177a34fa027c1bb009d08561b885250286438450084bb0fb65324a008121010e06ec1d382d3096a118434094f30451076e0ed807b04ca085418586f30d921c9c295874b147211142988ff51fee203440790090f120b6c328868f1a7d09960ed8265061704949ff426580f614ac3a58a39042a1c9c36486f30a66203440790090f120b6c7fb868f0d2a099469f42db995e427c343421583b60dc40a190e114021f6c0f2c12102c20e9ca7882ce83b701ec10a844703b650dc092867f06860b6c44a852b0e96079216dc39529d654f426995c5265a0574044819083b7192c03d8a3928020b6c39386f30a62076c406880f102240243c487630b390b6e1b885250286438450087db02420c2a10ac07b042a19fc32582da83cb3e240f281f91fca4d6c7b142db8a561d2c16d8f8903ca07e47f291771ec50d0ea1b812b0fb50c2e1d382d30d8d0856325807b0a561d2c16d94011f1208540fc82051fca3d8c799858d22ed01ee37c834d00f60a640a094a526e2448c11a81e317d2351a03dc07b12760a3c3e6407b869a01ec33889950f66512c18594371b56151408c8191083a103c0ae950c861712dc4078789101a200c804834d00f619c44ca87b30e2e1c9c295888f08aa0c2c3f88fa9051e41041d28b5486170a9c338944b069a2654969860d0aa607bc36887011f923dd47ca830b0b021efc3eb88410726197477183430c72056c6b88978911f02342f486ed27e21a341d183bd2306058422c8105189656dc8008a3a8f6701ec338834d06e2154ca8a8995053633d406980d50f822fa4167803f29d11c5e2928143140206440909535059d16762848717195e0a442ce82ff18b11c5e284909f0b3a2334343cb35143116764c68a10888b113451641db8a12076c4548d0513c90b6e25b81db901e1e240c78abf159a2af438a8ac8831f4cac14789e080f714ac3a78c0d0e4e01ec1a685010e2e19a42a987190c1a015c0ed852b05b611140c78c6a888b1b247ed8f591efa0b644ba42db8cd2) (ReplayFast.packedGroup 6 0x23ca0f2c1e5051e082a0f2c20b06ba07fc0f2850f04960a5c2989511101e404c09780430e4e04cc5e28b411672356c59f424b841607fc0f284890e4e092c2748b5f03d62ce2125c35d0a1e14c4a88880d0266403414d420b8416011408e834b0086092c14c93a91285082e0ff81e5008a05bc3938489044e13a41058c4c844f143c298880d201a4d7c4a541ff84ca0a3c13281e50a462f641b9850f008a14ac11382970ea214c48318739101e2044314868d20261d8c48182c30c9607fc0dec1bd26190b0ea318b7316820bf436e429ba8822cda138c80d201a09a6a208b5484cb07945ec82270497143c0228b450f9a032c4b6422783ca1adc0224215810605820f2c1e5042a0994021872706ba2dc416f9483167213a41254215844e0796022816f008607bc0f28339042a0b7c13484e911fa2e6465342698672143c2988cff1295085610a84e9195508561ae83390a1e4c64a8881a9018204bc10a41e598be0b7c65d81e52662316a113c50f04d2089c1388297070e1cdc67e429789d613a45b0427196c62ddc5ba8c1b06f9089e5a7959506d2089c39b8dca84d3011429580430e9e490c325826516e20b7c67e84e916be1c5459c426580862d3c5a382df09d2089a125cb431a862cfa113d4ab1695086e01f8a92842b331c58d82fd2aa630c202cc36b00b1082e0f58bfe83c75264356916f0c5618a44138b7929e61bb20d5c6b50fe501660eb959e8087010c02c81ab024a540433e955d059d06ae02180590df20d3410d803f035604743f0927306420ca410541ab8356143c0f18059069a076c406900d00861be410d8215148641ac14689e2842b143c835894a83c706ac2878059069a076c406900d00861be410d8b3d14862d520d5c03f13aa06ac49884b7101e1e2498a81e30a16274a0f1d06b051a27220edcb250a6104a622384cd18d501f62098a6480b3010c01f8059025201640ff8043007e01f20d5c03f14d101f6092807d1a4e06ac28782150a62203c40990130fd6076c1a2906b2b961c244f08a250c9618249879395143e32542e7844f07ad076e2878531101e404c4fa901b0c9623220d5ca6313a22a34835405983fe010c0ed8059044e078c0d58afc83c7076c28784eb0a62203c809880d201a010c02c822703fe078a113c11d06960a64a7d405983b6143c0ff80590429086e14c81bb29f50856513906b169901660ed850f147214c4407901303fe085483595cb00b2288210acb4713ea4a5c5a54129a75a241409482990642082ea3a94a7221d07fe0ed829103fe09a443241ff85220a3c56041eb86c204cc24c84b92a2107965fe8791181102c622680cb016106ae0d5850f0a622034407900d20260a440f1cb45255a290c1868bff180e4a6460241db807e29420d5d59508da2c8a029d06f03d616e41f84043807e14ac021811d0335010e0218053035614ac0b080450fc214143a789051126139c14c8cdb00ea07fa022c52b007e066a021c0530df214ac01f80430356076c092811d037601120edc03f00a605840ed81e31786014c0d58161007e076c0f187cf0089078e295803f03c9076e2958043053249cc0ed41598c96564a029c1e30a5600fc02181ab03361d2c08e816102b2051c02984e703d615442dc8a75263a07120ffc1eb0b7229d2029c52b007e066c08e816103fe051c500805301724eb2029c03f0a56066c08e816103fe051c0d5803f0a56066c08e874b0086082c190803f0a56010c0cd81ab0e9604740f1820b065209a40b0812f29a2014c060910f0c3a107c223899b0ed656bc52e420b920a537c89980e883ff14ac01f819b023a05840f181e58086056669794df06420a6c0ac41e385320dac295803f008606ac9c6819b0e96047493d890529c2531c44f8681275230ac3ba90bb01d106ee14c94a502262fa20d5c03f0a5606ec1b9819b023a1f84282890506520a740d541599a5e0564a6f93e100ea46420ddc1bb06e600fc2958751033604740b09489025e078c0ff82e700ea07ac2df95de83c7159c13488fd037e29420edc7e1033506ee295803f0532529402186fb02262fa4a6f852b263a066a0d5cd1d0c5618a4413856528de226a022d5ab035622a4406880f20121e2402281bb20d6277c94589ec83772b349458abc808b011456441ab93ca41ac5614119ab3617c2089c16d18f5014e9eb82810aa2500489987aa80870d2c0cd403f86e2010c01f8987008e014c06980d517d20b3c6318113239e1bb437886ab0e52247413e4113807e010c0ed8053808e261c1b88d21027e056c1678c63299e515c140827b0c52086c2e586ec808f1994113403f8326010c02393c30df614aca1980d302262fa41a68053007e02340438c6b08aa111442987c122520d0c4488271110e353c08194c7059a4ebc3e98a5f0c7e054c7e28f951f863f1c7d48e89078620c201fc34d01a64f0c1b88d2329f622446a4803f0cf60b3a089c52b008631a402393c301a62fa40898143088a0e9c043803b00824a1468f81e5091e41dc2c794388227010c02393c301a62fa42958c6902264f2c04393c710a61f041a1921320ee1b2c63194488227010c02393c301a62fa42958c6902324f1c93e82cf052e18f40894119808614ac14c8118808f010c0f1834d0376011c0ed8d21027204fc0ad820b03564ebc31586290aca351c167829d1abd))) (q (q (ReplayFast.packedGroup 6 0x3454841400f824e00c437d852702d2006c27d800f02824f1ca77813f0272050c26d89c70b861174413818b04fd07c6a1c908283d713ec242848708be0e7c0c840ff89f605a409f813901fe050c8ae833509b608d42b68853073e121c4ab94e71802108401d90a283cb056c09181150321049e0f282c100624ebc690801b01aa034c2b6812683cb00c49d7801b02b6049c160414389f613941fe8bc0824f18ac31481f1044a0c642439111073a209a04cc1270132116c2928143095a347c03980db29ae0ff404d90871801049e22d8525028612b41b890e11a3e01cc06981268133116c2928143095a452c2e081690df242a41fd822529ae57bc68f841929820c5c4ca4031803602640f284fb007e1c9c292814308b612b48a581eb29760a7c68f8073072a53aca6b8bc10062215c89383fd142907ae00d80990e4e14940a1914b08b612b40f284fb02d2334c12194d72bde45ec68f92850836100449f41e58e4e13ec0b485250286116c256914b147e1bfc1fd917a839303bc1ea415989d6142401281590a5902660c981ff0132072400d8141053e14ac0ec82c10f82079462093291691079614782912aa62b1a0ecc4fb0012001c091839f1782058426d803b011207620e4c94b182e4ca459e4099813214240e481e5174e078c3e641e589da4c9c29988190ed210ec5a441c989da00fc10d83630d3e0ddc6e0409981320b5424686c9007e14ac0f2874f03921a547fb41c9949a078c51241278ada53aa04cc2c10036026416a803f0a5607243a68355024e198c33981eb04ca14ac3a6801b050e064408a845f05250a1e295874d06e20b5400d8169007e134c1438293a9d626fa143c4d709aa0d5427d82bf08fe34b48ae82350c363562132d30b06e205a40c5813f027205744299271046a4574a6788810bbe08a20f5c01b0ce6198c1b884fb02d200fc29580090016001c091839f24e22f04a57915d09b61d9c30d9439084200ec22a8ced073617043774127803600fc088812703d6006c27d803f0a561204895839508aa31acaf641c98036026401f866f0222049c0e481eb89a6117c0c841c9803619bc088809909f600fc295872d090207241ca845518d63c9c0f58f74824f04440c5815b10a62efc243812722561044130cf27131e07ac7bd423f848a3de20f5c2ad1f9104460918990813300fc507401b8326006c04c8b47003602641498a2081332c5400dc099007e07ac4ac81ff04c208fc113811100360a1c5c9411192b200fc0888c4326522d2a130c1ff03d602644ac84e9007e0984056801b2a5e1e2440782270516104c5d24227aa5e1e24407822684c307fc0f5809912b213a401f811104ca54bc3c4880f08260a3c5ab8227870211c2088c98306aa089a00dc14306ea221435689bd18f20d5489886051a22202c00d8110844f0dd44c3916f0d5a1814405913083d707ac13087270a12242c40787892a5e089a130ca2303d71c9c284890b101e1e240f5952f20d6085601f8b308133098410a8099168e0a4e9948c3e84c3026458a42158132288404c828f13ed026627481ff01320854286823f2a5e1e2440787cd0a6508fe01f8b2d26522f2a113c03f20d62cb210ac03f042a1e2440784e919cd02660ff816309d20cec11380ad2a5e04343c3878b0f1240243dc87cb101e10ec485872702860a6c37b850d06be56dcac68533114a1a342d3913108ae131c2fd842d05860db417682930f8602641308627106620dc3ac87c5047e1a8c31d82b885870a3c1458b1e853702b4a978789101e13a42098aaa844f07fc274822702820a6c28682c32a5e04343c3878909fe402440783012b6e14cc34692f30acd0b0e274803f051e2cbc22692af0d1a0a449798aba853713a401f82150f12203c2098297851e2d6a113c4e9044e0994a978789101e37a2132c03f04970a3c598422789d200fc10a87890f96203c10d843b1839086e01f8ab916650856a9790431665082e4d4843a83ff288c0f5c28f13f10796506828f13e1078e84f878d087506f62268a32823b49f416740b994d60a3c54b4043941228a201fc2a715b600fc0218167152501163c4900d0dea05940c481a10125010e05c8125023a010c33b804522325314287812702fe14cc2758c5d051e2dba0bfc727101a40340bf4127a61e31aa021c043023a02e40928045024e078c0f2828f017204740218045024a049c0f181e5037a21640ff872729a613ac5b981eb168107fea0a864b11862dba0f2c2150e4e316ca6984eb03d6301a0f1c80d037b403405c81250086011409382150e4e05fe9af88fc824f0d2c09380012419047605c80450ab202e402190ed0cfa04946318045037a4eb419095010fde00fc295874f1752347205cc03f017204740b3c28f14d1049e1a582991982044ca5281270045047610d80b982fe0a3c022852b007e07940ff817f023a02e4393816f052e0d74a8881331295047608e834b02ce0a641b5882d25a902e6022811d14020d2c10a80b882ff0114295803f03ca07fcaca811d0416078c393817f02de089a0bfc3730df604741a58167053215d496a94c71ad502e698e850329be05fc1908329016602e449594a702c1082e0f2852b007e01140ff959504150856500811d06964c74281817f016602e44958214841732dc62f41ff823a1414a6587e10f4e57842058b290a52) (ReplayFast.packedGroup 6 0x4c040bb82690e121c1c08280a91872182432583a5192a0e2c0e440cd819e064c06680ab001e000c39388e10516281c5d2829b11c22eb41a084eb054e11344d1880f10261e2480987eb260205dc13487090e0e041405480ef173a18243258ace819f0334055800f00061c9c47084eb05162b5c53c40cd8156003c0018727053623846268b93019a205451240cd8156003c001872711c2310c39388e10536313428484eb06962a5415389a3101a203c83c88030f1209a40668c388157003c0018727054e14ac0558107019e064c6348c9d0616292c3468413101a203c40c907910061e243b4952f087632b461982692ace320c06089ee820f02ac0678ab71a52292c08384e9102a32b2083c8651939033e05583030a561d447c440ab80061c9c153852b0702534c406880f10061e24055819318d23114513868d089a09941348c3b074a0b0c8c1812f098a30f469040ab80061c9c630838129a6203c3fe80ab194620540828821189d02ae0018a9707361c9c630838129a6203c3c482a703da289c0bb8265015609a461d8c4529a6203c3c49301101a200c83c895d0a121c7406580cf074a24544778107098a0fdc41e84950d2618921cdc38100061c9c9df8a9703264efc54b94d3101e1e24406880320f214241538a2704ca09a461d8c45019b03344754381ab2a205469340e181fa075c070437d819a274a1b6cbb1001d0d864d18aa086a7149c3b7434b89d64efa1a2c5b905dd0d0e5219441181103de06580f714850ce6a688908865328a41ab8c5086372c84ac28baa821b32ac0868bf6861f3224ac28bde861b4a943c942f997ee2f444cb8bc685e70cfc407939f10310bb614c94c680fb0d6c03e42e78c462e4216dc729095d011602287ca824f2f444518bc68117049c5e0404f8116013a161c51109350afe289902a85731554671424386ba090a152c16b18a50a7e11e800e820304041524151816a0542149c7410d9909a61ca9301135a04140548269261e163c0f84237899a0e542238533101e1e248098236850b02a43048ee684d34c3ca75845d0d0508de4cf87ec842b13a4284852f1041081e065891483ff3d247ce918b1df906a60388052830b14242878a90816702cc625417f8412081c72b411f8a1a06a203ec50912f501265598aa5053629fa007c00f00fa2d22007c00f00fa09a2007c80d042a01f4007804920f240343e68a8d18822a4c0658a43030a04bc601852305090126007807d0e4e14240248a93101e404c406900d042a07fc01f817f1882032c9dd8185061a04bc11b811f17a2110462e84eb11c21c1c62d864b0d5e058424386ed25e60acc90c42378e4e01f4024803f0193312c5e880b385363172024c727101a4034064935f03fe0d4c10a807d001e01244b0844118063104425823725e60a3457c4049801e01f410a82ed0e4e203480680c926be00fc0ff8049101e1ff45e88441180631046258c5b046e13a441081050fc202cc1468af9251e0364aa942718bf6189c3d8883a842b01f410a82698f9a12da130cc5d1346310210ac0c900fa20348068c5f0b5a3102064c00f152601f6147807d042a03241ae850f05ce1f24806818901da12da064c35d007e203440c900d0ed2032210ac28f042901f6130807d04d21ba41478b6f13462d52130c261051e09c2130c07d04d21ba4147800f14d609844d18a6484c30a3c007807d04d21ba4535803f14c207fc08f852b101e404c461864b261e121c22a912b12760982134c28f001e0ae414f82bf052600fc13487c9201a51045988b590fee2db2149c00f03fe0a3c03e82b9053e0afc1ae852b0e9e4bac149872705ce1f2480690092882326caea8b6c857f299422684b6853f07fc147807d0572156410a850f04d21f2445581ff051e01f42ac8215201a51045ac4269807e2cc45b7843b127a402c14f4215801e29a2064d441057d01f6147800f05b609a403e82c300fa0bb410a8b5d01922dba176c661058101f603e8269901a40341348a6885870bb416187c885db0d74173c2e704290b0e287900d05850b9eae98b6c85b7003c14782b900fa00fc16d900d0f321f2443782e7066e2cc2173d34d053e0bd410a42db801e0a3c15c807d0a1e0b0ea20893b0ad62d4a03eca6709d201f215cc28f001e203440c8769057229a215fcb2f2ba62d5a15cc28f007e0ae421d8b3085734024147829f85220b045638b7104362cf214dc635121506a61af81a88527047c20a9266850f0c5cab64265989e089c630424386d20d945cb42378a1e04bc179413b82760a7a112ca1b22e2284a10dd2f10c3a2c0a0ffc00f2181050e3c38859125904c622489fe819f033c0989316824f05b40a140ff86022c6204cc2b306d634d4011403183fe20949d7401b85222c12007c01b0062064c01f852b001e259c04c8958801f0b0401f800f0062006c2958127061e0d541ba85270df603fc69080d301aa15b40f581ff224a421c84181f108be076489441ff904a208a093c4fb0a4e4ebc63488250222049c2438485073a11744134127822a056c0c8400f858200c4093830f06ea149c00d800f1a42034c06a856d03d619e43338827046e0894a4781ff072a53ac1f7845f11bd07fe01885270036003c69080d501a615b40f586790cce209c11b8225007e049c86f84310a56115409c839f0f82506419494488273)) (q (ReplayFast.packedGroup 6 0x1b84067814101ab4bcc4a940cf80924302055c36d009203542848531101e1e24023800f06a208bc30c80ab0161032602489e5053627aa058c049030902b61d984b08093011c0078193015a033c47d8048815b011c00780cf285223ec058836d019e011c007942911f602b4a4188fd06da003c023825f0296044c059c291161902c6064836c815b0db400e8bf7003a332414d8caa808f0db40588159008e064428480b3015a003c0b481b906be103450284ed03be2ee2023c0b3008d06460ac8190837302cc5c84191816602c40568bab02722812059c0b30516234a0b4c01d0a560dfa059c28b02d2056400e80b1015a28a438080b282d305641458169001e0074295837f18c905a605881690159061600e8a4882d3003c5d8801d18ca30a41944139827254ba0acc193016105162278158827f05140ee40d5803a13b42748a3a8163007405882948093003c5d89429009102c605880d506da044c5d5813f177213ac3c88ba2827f04fc27680cf140904fe1b48d43176e5624007411386d21bdc287816509d211643c88dcb26aa4b1c907869b018609c206ac047016324043cc886f0162155c9df80d509da13ac00780cf17620d9cac48a4681ab13a464440b1803a02c427684e91492033c65540b186ca00740588c9a808f00745dd403182ae12ba00ec6fb0a5600c41b9801d007e503c1a4822f000601f406a804701aa1bec018801d007e0dcca07807d176204fc089942904c205a46948133148e350427581be82d30d845594113869220344078113201a404c0da8537256e4d7c304884c81ab00c400e80d5007d04fe4a58a891a52300a089c80d201a4d7c066c8611525011e0b4852714820334023940b0f82064409f815b086e321206ac22f0c321cc426840cd8ea231a486f93c7077501f61a4811303760a6490694a519c100760078031003a2ec428480d517ea13ac0668a0f00fa34a453f83770a66203c8098b010c124e24461864b0f1234c405488190ed2149c0dc8bc7024e09045f98ae522ea56040c28256837300c400e8bb10a1203545fa84eb019a283c03e8d2914fe0ddc299880f20262c0430493890f1234c4054852b130e1d4412b88e5052206e457240cd803a03545fa84eb019a01f20c2c1b90b96015c07c819102531f040a8885281ab003c09485010062198403e801d17622fcc5078d291a0a29fc40c876901aa049a094c03111f6003a066c19314fe21945ef407d803a2f42018c01d16420a2c00e80ad0a560db48fa8a2300fa0074056803114f501f600e8b2112024034406890b0062033c5e64031a85200fa00ec00f17621424066801d054e14ac0e48337030a01f427681e5130e082c14d8227006204a4299880f0f12404c98089ad0e1204140548214844f0a9c1878c2113460d64179420b9932082c61741e580fa13b4153801d001e061419b8bb10a1214ac09881e5025214cc407878920264c044d687070e120414054864b042b182479d41e5854e0c6c187835b05e6268a0efc2f30a6501f603e801d03be07944c38a2f129611dc4d141e580fa08b20efc2a7003a003c0c2807d148d072600780cd00fa007415381850392077c059c1ed1a4e14ac0598c4109f6268c407878920261fb44d682850e1102ce00780b31761077e03e8a2283930a9c00e800f030a31720d6c7c116f506161ba873f28d60d443bd8db10d4a0d4a083c37d13950336860807d8326003c40a80cd0e4e061400e807d054e012414d84eb020e21946444185803a01f40838ab306ba2cac0588c9882630a2c5dc4107819e033400e807d01661c9a03ec899001d00760078131003a041c03e83510c32291464b84ed0826203c3c489ad051602a48228bb682731e24569413180fa316a083c07d003a316c007828b11f62eda03ec1850392041c00e8131001e0cdc29383511762186481e89610c96199c0d684471a8231ac276839500fa04e40f2840c835b0c0c19b84b705160a44407881110321edc3b187690dba10ecae9868d06224ebc15a8827035a2b545c3825503be1d6a06ac22f28920d441ba81692ace0a944a380d5042904c60c281c9020e007400787cd000618645d8852b096e203c3c48c41144613b498089ad020a02a460084db07fa07c4a75839f080230dc42981311176348210ac9bb0e360e0ca8d41c986da14240c281db101e20643c487b70ed207240c2800f2ba60d6c1888303066e00741a88619207a192c15a81ad04aa095c11780a9140656a450241c9830a312c1138a22830b064c083c01d2182041c181800f11f602f4651815f01ba39fa083d0c1003a033c00788fb00062ec46518185020a1f3425b8a93042a20344398b8e819f205400740cd8006003a055c33f200e05da00ec00f0156000c39388e10536007440a8ca6803b033c06680ab001e000c393829b11c20d04275852b003a28dc51889a310ca203c40c89d920261da42938c690e121c1c21d86090c9628649c48141027618bc0f28191073a02ec64a401d819e02ac00780030e4e0a6c4708ca7001e033405580030e4e23841a084eb0a56041c634801d101e0bcc3c4901306b24c040bb87090e0e041405486090c964e2464a839d0c5e30b200ec50909d6268c00e85330bb631b2083cd291561033e055800f00061c9c14d88e1068213ac1538c4d144a310c22689a3101e204c3c490130fd6) (q (ReplayFast.packedGroup 6 0xdcc0d3824a83bb1c740ee4127840e2fcc0ef8bed03ca283c09390db03b9081e0a281df17da2f441058bf5040e2fdc64981e084172f44085824a840f2f440f28a0f028a08541058be683bf2f440ef820717ee2f441ae81e5141e1e4c3cc901310de4b045f982371662042c5fa84f30462130a11bc28f17a1081e0a2851f046e081c27b8542840f1e5440287970eca051428f845317be2f5c06582070c3a1cd4462868d178e04cc48c423783be2f42103c7970eca081c5ef4231ab0e518a001c0031071089e0018b6a844b000c228421586d2146c43d88690f2644240c3868d1915050e0018bef0a3a283c5e8804517e61d143a18bf517ee082c5f384f508b646b40a1420b941e13cc19d89170986244c14792f10b4e076c5e394230d32406c68081ed8cae26020f5c003032e2fba0f2c00303322fba0efd44117bd01160018bd117de077c5fb874117ea02ac507828f16620114572812701c207861458b7c824f000c5e8835d17de2f1c0938beb05fa1f2c5f693dd10f62f9a022c35d060a4f74022851917bd038607092ef20a5077e0ef81db17a1077e001871d17de0be40cc8a0e83bb2f445fb8bf30156283c17c81db85160a3c5be8b3102960a4457241d989e2244a0e4c1250cfa12120dfc06727a106f6376874880631b0401841bb8d7a51620dcc4f90e8a150a0d6c6fd0dfe015a0c9d5ff2a76518a0c8c1911721063e0c9818f0bc605a45c84193831e17a40c8c28915f1063e2f181690bd212f20b4c74302d2061201ec4f9007906161b9927682d32b7497e41598b1a4dca04bc5130dee058c2798313201a4024a81924d22124bc434d8491098e025c21c8270828b000c5f7404586ba13cc19d90f1124e01143e44141872a4ef4386848082731ca41ff8902823f047c53e8651150504a649c8fea823f194c4be41139552192c4038cfb1fc504460248c5a81ab346c06a8fc3079e3e7206ac3d32921033e29182da8193254455b40b186d607848c894a481570664023404b882e29ba024c28f16d9011e001804a807f075caaa403d8e8a17f200ec0032769003e62b8003801e00fc023822f0006033c1b8803d06da0d24058801d0092412c56f88691346427c60b4049803a13ac05580b1001e0db401f8047045e000c0678371007a252c34f8386803b02c4055835f06da0124276801d213e1a7c4348ae31b810076007803f008e08bc00180cf06e200f400e852b046230ba024c0b106da032484f886f0f8e12dc007803f00920074295823103790326007803f008e08bc00180cf06e200f44a540ab81620db405584eb01920d8c34f8dca8193003c01f8047045e000c0678371007a300a055c0ab18b902c6007836d0a1200fc0648ad90161032600e8cc90157003c01f801d0a5608c201ec3490ade4dc40a0883f1826524a012c6f9054a01f2007c52b003a003c380874d007a00941b68509019204441a38bd119e22fcc055814517ad00f6007811109d603242868531101e1e241a3803d1d52404c80d802517ce11ac99c85f90c9a15ec14f8377122e2f44187860b2b5e188447c400f81920444276850d0a622034804836d213e003c0128bc7022603540ac8bf481ab011c007822f004a00742958c5d14f6042c81e81410e9e1b8406a4113809211f2088c0250092283a064c025003a2fda055c4fb09da08da021c291160d009602180ab004a0db40648d0509da203c3c49301020a404c0078049008e14ac088836d0192341440690090226427c6174113819213b41b68d05101e1e24980810510321da4809800f0092011c29581130223406c32591ab0222134c22f819b025207aa089c01d18ca10ec61a40c981920db42848049022613ac298880d2012427c4a54113944e078c50d40c986da1424024801d143a293c2758531101a2064806876926be10ec83040258192011c055836d004a13b4682880f0226047c1af8387258e0a44346861d15de2c6208fc02501560db4682880f02263172012c00f019202ac012835f0092011c00e852b0e9a291c7c484eb06024b1c5e789e6804b02ac064811f0a1a01240f6801d0a56289c6938531101e404c383874d0c963e2401286f1055e0ab450f8eef1e664fbc539411f86da0124023811f06be1d1c1858387258e0a44346861d15de27a208fc049144e238451240c9808602ac05884ed06da341440787892602041409d800f0092011c00e852b0e9a3e240cd95210282355c0b081d9190e02140d640ab808605a40074043809200740218a39019202ac2868531101a203c40c90090f121da408f836d2a5e427c0c795210ee22ffa08fc049008628e4055850d0a62203c809880d20120324112909f06d903260248043147202ac2868531101e1e24064952f067e011c007813906be047c96382f30602187407e8b0e827301240218a3901561434298880f0f120324a978c4f0227548400e852b0e9a3e22064c0ab0086012451c8047001e0db4089833706be047c96383010c3a03f4064411380922884024868b144d02ae021801d01560db409c8caa8157012400e8a3b149e0a6c1b640438156044c1b6804303c6061409c8c20830b078c4a54043808604e4682880d2012427c5ff40438a1a0614021880c830b01240ed404380920074804804282b3011c117835f258e187407e89528227003c81e810b008e08bc00e852b0e9e) (ReplayFast.packedGroup 6 0x13cc3f641b7836e42120dec1ad138d066e27a851d1792116caf485c10906426c00382dc82af011c64982c1126e011c6498c8f0e86055c29186ad0df604f468886ea832b312c0228c5d2b0a288a0c6c443097e10fa0b8d14b08b6219a0abc0470d5a1d0c0ab86ef031e323c2d98171062e0c84acd85ef0dd60b1c0ad84b102be4244110418b8316063475082d71d6d063616c82be83173a6c75841579926323c3a186ad03161bbc8b1815683171d0c356817106420c5c64786ef031e16cc2f7867505a1055e3b082c0829b41c44dc8712827b116c2e4914b027a022a096c6a719d5045e78584931fc5040e2da896281df08b451140db89de1c0c23940d3880a42a2050c6b10d76439c98d83fd02ad01e627b804680ab1284253841880530c6c023401d89ea011a001c0ab0002166402692490b8a015484883d9020624fc03c80032256007427b831b0052139484083fb07fa427402b802301b606340c582a304da0aea014c00121220f642e280550206000c895801d09ee0c6c49f84db0052342c8d84029800644ac02685c500aa42441ec8103127e01e40118029031a062c069908120fa127c9284029809a49242e2805521220f64081893f00f2008c0508003225600a415d827301b900a649f8161094246c2001c001009a492484883950b32171402a83d90052040c077893f116206d400180190142028c09681170996134c6b3861119e6093c30c89c50c7e11843238335058609cc023907d05f21ae40de411787b224fc2e28117029a129c0b0414d89ca13dca74819a8007171402a83d9127e01e4011811701b2036c0a6827703ae25144b58002822f0f648d8893e8207013492485c500f2166400083010136008c08193d3022e106c3ab9080822f118c23282c318a9040e02683010812107403c809b004617142cc80bd022e44ac44888dd003a4bdc08181950586119485d8cf68637171403c88a08603171402a909107b25022144c29105122e42179c01b0bd60ed49e442e3940a2e0c4eb426984d2035606a83f30035099e27c8046848300049318401215106ae0d59542832f0e9400d4003832e000a077ce1901ea03bc73e41a787e2090400d4177a792006a021c4fb09e60d1c3c490130fda05dc68084db1a65006e61b8d25051e2d4402382f306222a74023801b06e6069c1ae82670e4e0b8c02187c9201a4d7c60788d118fa31fc6508bd685c700ac1a4940f05c61e4c8258c7e85c700ac9af807d181d099e0238373034e324c63e826705c61f243e5831b201a21eca20830085c700ac45182e28637011c6498c7d0f921f2c806901328820c046ad8c6686030dcc0d38c6e84cf011c6498c7d00861f2c3c49013060210d480d826686030c04021c04300890c0602387c90f96403443d944118dd006e00d8c8085c70c246074043808e10ec0bd8c7d11a2303a00dd041063631fc02382f30036010c0228349036a34941bd87de8087011c0cc8a2b00860c441718c0f153a0a2c1968b9a85c7561418d804703c610ec18087ca80870c6c0218311153d010e18d8047033228ac1458b9f05c6303c0a5804285c70c6c02382f519be10ec4bb87270f920b8c63a431b86220ca4515831b18fa2a744cb828b181e2e6c1478b51065b052c00d431b8636011a194c0471972410218dc93720810c460cb8046861f146c1b4900d2012540c39195d5025e1a345e4872686170dac015940f00f90c0663b8c7310f631fa17cc4cb2be10a0e28e828285e706645154101820234aa173c37325cd0b763e8881707f611ea16dd18b040220aa01fc36b007d0b0e03991f68537011414d8cc50cb6329a15fc2dd1d390296052833480f70dcc03d42b588760112124c235266e029c13d904f20a20922130ccbd23810906545824104c2394a153ccc7254230b2114c22925ae088214fccc722122ac214dc6530caa32a214ac5ab23690a163098aea84e301048ab42698bda32d42f940d181a22c2a107c20f1c563abc0fa8ea6841f083c71281f71c45083e1078d3681a3034452c42658c06109a130c3c71cbd092e79395bb17e238fa120c3d31ad908de1738c5e84670c5ca22423189f21852113c69515e9085696987d11329064e279835f0ee222fc3e5864b2026064a105c51f064608bc119873b24ed081e1da92a70b7a29c20c9c1930de104d61af92c110d6201415f851308b21a3c24a80630ec621a43fe87fb252211bc36d82fd060a04d42d183c3176501463a28050801f003c62d874518b907ae11381eb032e29a20f5c0ab13f22d9410381eb1679081e28a822726be04cc3cb87950eca201427b948316e21d0c5c2885d088e2d445aa83a50196110c5ea891883d72d241ae822711a22dc40f58b6f0f421d140228291158e081c3c987892a5e238c5ae42078a2a4e4c55781870182556459341eb969213cc1458913164e086c1488ac6823f1544a6a40c9823e03220f2cf4f1df2124c7b541e1a12a35120efc54f148504269c18109065e0c740138609272107760b584d909be05b43dd802283b70cb400082c880070074001414589e626820a1c519030d049e1f380410741011602281eb14fd01160f2814517a2049c0a1804517da2fcc3a18bf72906076c5e3400d88b613e437c851d11b2336462484e50bfe0034481888b0e6a16f48e4412797a207840a2812717ea2f4410381dd17ee))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c8af8c5e82fb0c4454980470332288c0c883bb25b602cc1e78c5f015249343c98789126e34c462e411998060c4454981910776012c837811918b6317c34883cf24fd03de0c883bb00960c4483780f702320f3c05b4119845e0dcc96d9475121d03de02580470232217407b804a8233057403a805281ef011c188906f01ee17742e186ef0e8a0f6207bc3bb008e0c44837803d07b102ce18880470332012c07b83bb0322046457889e714b22c2c58c8a430f261e247548105124202cca978175861a011207bc311008e06640258291077606446208a931806290c3c98119144603dc62e4119845e254c30c923681ef1e240c883bb008e3aa40828921016654bca158044809703dc0258119127e05d48379533034d05d602580f70776046449f8175032208bc13e8321062e0dcc6868253033603540be86190e92107a0cdc191077608bc02580f7023224fc0ba827d06420c5c12985f302fa34348bf85b70f7a0dcc023831109ee41d426a909d2326150c03783d482fb48949318ac524ad05d693a81a712b6475208cc191077608bc07b804b062204640ba817d062e09e46868253118254b41e783d282fb0eec0c8822f207651d208cc22f1a7201aca668253011e0c5c004935681ef03dc08c4175845e09fc13e94f11a0d0466023804b0a82213a07bc311008e012c08c80f726d240ec1dd8191045e13dca3a8321062e0c9c1b98d0d0a8214e40af8253056e186430884032a8a34e427282cd04fe18fc340928706f61bba08cc1190776103c12b4119a43e48942079237032103de0ba804b1c3a03dc0be81750096011c69c81e728e621dc2df85c3113a15040ae872705d61bbc08b82f70786082407282271d9d03de0ba804709ea012c0cc831107760644117854104f6042c18b837301ee094c0cd87730231066e22d872709b6011c27a804b03320c4421483bb0c3203dc1eb417d82ea012c023819120de13d49b48c270fe209fc03b851d12d217242eb819b24d645ec2018257077505d61dd8191045e05d430c8cd082eb0eec025804703320c44899903b01ee0464092817504ae48fc46a41758776064411793690c2e100c95f8253063e0ecc39383d702d20bcc315854105d504661dd8191045e07c48f886170c22134c22d845d00ae1c9c1eb83730c56514486440f7852231045498a231806317452184f3068e1e4c3c4901302ea04140f8870b090d02de05b8a5715d22bfca468afa816f2c6c57889e714b2265c58b404b878e0c4489980a9008e0c4408c84470a82012c148807f18822a4c07b8c0280970f1c188804707a2443c009807301ba0a1c0cc80a9018244a40378119082e0f1431586290a3e09e41c28405045e13dc0c287bd07e213940de80b706920934025816108f205f20e1caf113ce2c640ef8b0a816f0e1412a81c3016d0fc618881dd0e4e2bc452c8b0b0266065c6a643c5888e0f141ec854106a21c62143c311008e066408c8417088e0f1c894910f002601cc06e822f00de030405482870b9a0dcc1e283d90a821c621ecc3d70e4e12c43468af91636279c58c84c314b10f16148807f15261ddc62f4119878e011c0cc912906220f44887801300e60374117806f00e213dc0d3811905f2150c0e8851f0e4e0f1414385cd06420f6466d8e3507ad0f662f991512a9632fcacb43c5808e0f1c188910f00e60f440d3811909ee150c28f928682330f1c1888047221e01cc1e881a7033244a400980dd045e01bc88082870b9a0c841b9816107aa0f14258901f0dca16d408c43d5834e0c4439383d50dca0f5c03f8d6887af2c6c578948314b10f562f981a687a300eca0f43c7808e066418883c700764e5404783d1079e01a40358ebf1d5a3acc74f833f03f20b5c57643d39d7e3aec1808ec887a300ec047806d00d610440c883cf045e09fca3a8373250e3ae475d82d11d910f1e1e38311079f0f2c1e6cc4101962a4a1e5c29107932c2c0658a58878f011c71480f503223afc2088eb900360b6c7648ebb20de17cc3de827f076e4a1a1e2c1472be50f0e74182d11d090f06af495ad11d90efe1df80450166195458b43bf852202cc62d865500890d3eae0834e85db133c342907706920bb21d2cd0918b5064625e8190854f0a9c1d2868f18610eee2b0828d85220a345a443b78e860612113c22715e61a7c58e40b38166312a1dac4330b560174135881c8767147485443a985f207421d3c5d904490e9634a82a687373bec7b984931f0d0e3e90f91ef19b641d21c3c74102150e06358828486ff13dc5c2437d8b1643aa0a0c3950df20504045848107f602144b2437b8c7a33721bbc6130b2e1c4a1bac29118b50db613f94750e6647f21b3c16d02d6237a1b2c4cb19f24a140e843639f763f241618fa286c314740cd92b486b70aec52c4353877e17421a5c3bf0ba90d0e1df838e86830efc1d44225877e089200dc3d1003501fe03f801a867f112c00d432f879e006a196c3cd00350ca61e5801a86370f2400d4301878e006a16dc3c500350b461e1801a85870f0400d42bf87a6006a15dc5cf00350ae62d68342822f045c7da42a38b4a0b6a14ac2fd251900c62918030840f055c103400d8e8200320e4c4fd0391017602e829482b316e40ac42738ac60ae20edc31f03b5049e2c581268377148c0dd426d84ce56e2127c7a1008d024e1a3809283af) (ReplayFast.packedGroup 6 0x85214cc0d3008e096c361925f0e1e1c342a0814903a2069c26d814d2b05096e0698d030d0a2f643a4414d80820852069c0470292147414c814d0c8a452c95a88f1212200ac12d82e9064a034a12dc32b01a7034c074414d8532340c0a481610332476c0a6817701aa424429e82ef0d761b0c84d901f058a0b1ca49892306460c94193917b11ae101412d82c0829b0534179899309610bce2c485b70bd5053628e814d21221e94177901f20e624320a6c589096212b435d890d0996053214cc2990292147443c84ad09b612c436186bb2be606641b28d03050a042c838814d0632165417990648533052443c95f31a061a140a4887909621aec1fc8d0305320a1483942998292147425684df09b612c435d815f03b657cc0cc829920ee02dc9d4858f069250e4179d39521960b02175c15f25aa0b3c18b8d392b3d098e2138d67084a4c6c1fd803303a109161ac887c847f222402e85f281833e9c0608e62843b1a147dd41af8be6017487541a989ee46ea05ec5b30be617bc9439101071a0bca033c2cf17c649ba02fcecf0daa3b3202ec0bd00ce162c2f3805d212208741b6405d8352163405e80671e4e162c2c385890bce15440f7805f1ef23e5c7e98f55007249643cd8633035e47041698e591d82174c02e83831fd506be05e80670b0e017c7bc85891fa6163479381ef0b163e5c01c92590f3618cc7aa8fab00ca47ac8a7823e80bb01747e3405f8352163405e80671e4e162c2c385890bce15442b881ef048a08848e0805f0f3618cc42281af05d6097c131831101b90bae0f7824500be1e7c417879b0c663d448f591891f5906be2a891c1209e465c394871d04be3d448f58fb11ee23ebc36a82d90b5e1a8202fc05f035e51747b6423f84be465c7e841a9817a019c2c585e7008e08fc10e909103523e6a11fc067017a179c2f281ef05d5017e01c805f047e49641228fd285d71634793858b0b1215442b88f9b1eb257b401c81b30f3618cc1bd82eb232e097c8f58fb32382079a175c2eb21be3f5c06e805d1d8d0dee31985891fb2161c7ea858d1e4e06742a8857121ea3f5c2d585f700ba1d4c763863b05a63f6c7d988430be9019e2c585e700ce0dec1c284551ec64244186438586f6019c1ef43838e52413a1bbc2d71e290c36731880101830b6c7df4067839603042f3858706f61634110858b1da2115427b8067062204a6887909d085103060e585e5018204a41d285870bca0c340884129839604a41bb80c10bce163422a85870b120dec8fd8383209e465c186837304f64fdc5b78b49008a0c0ca9243838182072c13f831116250dee2f3842a86ef03042c685e708aa161c2c485e5048a0a3c1c1827f01ee413c573837306f609ec9fb80450a82269c62e4129818215442f381cb0b1a08848e0858b0b0e16242f28377070609fc827837304f64fdc022837b1e6e1ca40944383847a0b021bdc23d02210dde7db8f9f1af23caa1bac541008d0db67ca8e5505b63ea218fd17b254d0c3607b899c85e71cd40c29196817b179c19f80bd059b2d541478c40817b17942c3858b088e179c19f8c97084a02a438f8589017a40f45178c99068e34c43c78863253240e4644883500890afe3de8170856f377c15f8df2854f1d1465242a58c260e741bb86791316166a143cc91193207ac5178097193509368d092a70e79029605284e4844f0a9c34e41f99fca0afc7e641f18d6a052467c41e79f4e3f341978e6283bf403c87841c78ebe1f7a0e1c1a70a82398c7df83291fc906a672e82db1f65066ead1938e831718f4733411ba03634049a5891a82332ebc117861906a20a941c140f7862e463a05bc47b293902ce02580ed00df35747e5404b9d9e3a7c2498eba807b0c4401e80dd035200f40238311009601bc1dd8373045e02cc87d80f70136347442e88df00e6243a037c1a9007a011c0cc8311009602dc059913321f603dc04d912911be01c40378073126e0f6408c811a816f06a401e80b7008e012c364851d031603da0c7c2ab1dc903de18880f683171b24033806f00e6193c363403d808e012c229803c82fb022404289b2807b012ca048089010a02dc1dd8191007a08bc13f94cf06da16ec18b8373212a095482781c714022dea05bc17d016e011c025815d08a650220bec0b7062201bc07bd10f016502de0c5804703320c440c880cd01ee0f3c0be8185016e066c148948d180505f6023854106220f3c0c580f7019a064405980470096063c0be910f0e4e019c039949b121e066c29d90c8831f0eec0c8822f06220f3c0c580f7281200f4a3a827f06e6480c856418b808e0c440c880cd079e0edc0d4818f007a09fc0c5861d255630c20d4c04708a6012a0cdc04703320c4405b829118bd063e025817d0e4e03040238199062202cc899809b10ba02fc49b818e82fb0c440be809b0165063e18880cd008e06641eb82911806317c62e8a230266060c34f8793112e3c1a0bed43f01b10466059804701ea392c0be831114b6066407680f3088e03dc08c80b70afe070a0bec311088e502404d80d90622012c0668447077624dc42e94090352066407680f500de01cc1ec829103f2300c62f94b51c5d046614882ff180503de1ba8b16807b41bc18880470096066407b83bb03220a441178a23152604640be82750b7e51d401e893f034e3174054818f1a62)) (q (ReplayFast.packedGroup 6 0x34c3a486fb01e2136c13983110156047c05f843f25a6237c49f80dd00e201ea078c3d901af029406b40db8242512ca0582cf0c360fec1c740d781a60f644958023095a0ebc06480b725a60352052c07902da40fa045c3d900f20f14069858f0e1a1d2437d808b229a1a1489e868114020d24230845102b6051c16481c116f6008c8908d170149022e1ec8079078a034c38687490df6163c22d813d0d7a449c50086df0256022c05b88a70531029e06d8079014e0f6406b858701de03941ac83af01e2042427240f1862211aa072c07907b212ac1f6864f080e10741cc81ad01ca1392077c3d902ba0ee425640d781b6029c06b8311156a1bec077808d019903be1ec80d5083a0e6420c80e583ba03c206dc3d9014e034c01580b70172032412d841901a903261ec92851a3102e60e8815d034d02de1ec8211042a2ab2053c0d701a60c4430480ab07b2115c26d84dd09be116c23080a7016e101430c80ee816f2a4c5598aa509de207c42f87ff13ae50b43c280a9020a10fc1c59263016e0b3c064846e814f0be4230845b09b6034c18886090156029c24f83ad19e60a148a680b907720f74089843f13b21d7c55b40b985f2034c23082850e92116c679914d093e128426f84dd09960c4430480ab07b2058408280db0226161c83383270581029e231846105f2035c069831101ca0fb40d3841d073202e40a384a31256029c30c8cf316f61d24086c1bb01b9029e17c84db014e1014077ca99051e29b2053c74910fe447430094e31a2e029a05cc0e507da0e2c188845b154a118422b80d30c1202ac0b0844d020a33cc14280b901b727643c28ab6817302e44ed865101b502e696f80b881cb116c17c84df09ba136c06b80d3062202ac0af815d011a12c422a87d307d6164455a84050e5625bc04a8903071e1804167810081af0c4454980d706222acc30c816681af1c7406983d90e021d2412540d382ae0c4430480ab0262083c0698167156a275c066835f038e035c022958505ea2a9454484cd0331034e098820f067a0a3c14886090156034c07289e713f203bc0a5894b2846207c38284ef0c9628d43088bd3081a0e540b886ec81a7083c1ae828f052204c43048157015629245b88b1b08da0f0c06b8785038e0414022810d05ea405c26680d3186111b61ec824b80f20f12107c311152602ac30481570262317c51180e5a85a34040728a8082630f640dc8c5d07b206e40988291051e2c645b783d903720c4455981571992052c617820f201a16b464c420f845e1f2421d80450c22185c50090310042358c63841f788b6420a075c24b041e039c0758e1f1c2a07dc70b446ba13a1196205893e88b3069c06a86f907b211341cc83af050a448448344558b0e26aa229c07b058111461ec9540889f0cfc585444d929253d2225c211042a125a224c589071a1baa222c4431f2a3e4c1808f9c8887110c7d482d11f85110e161832d1f69028e10282131e51011e051804685df0bbc02342e985d2011a131c263008d06a60d48046846308c402340bd817a011a186c30d008d0a9e1538046888357cc02343a98752011a1c7c38f008d0bb6176804686ff0dfc02341d183a2011a1d9c3b3008d0f061e08046870f0e1c023436186c2011a187c30f008d10fe83a8046887347bc0234015802a011a17cc2f9008d0a0e1418046840f081c023405180a2011a21bc937008d003600680468417082c02341b98372011a0b4c169008d06160c28046886b2004023443190ba011a216c8d9008d10ae39a80468853223402342938526011a211cb85008d107e5e48046882f1914023441591a2011a209c89d008d10364b48046880b15fc02343fdabd2011a1fbd151008d0fce6cc804687e34b3402343efa25e011a1efd07b008d0f6628e804687af147c02343d58e82011a1e9c521008d0f462298046879f1d1402343c78e86011a1e2c543008d0f0e29f8046876f14f402343a58a76011a1c2c539008d0e0e023854105d10b9e173804684cb011c2df84f70af2099402b4171808e147432286e502e10e061b9823e83c3011c27b85b303c10dee2a883a0837f06fc887436580da47da0bbc3ef02ed0d662c38a16868b25044748ce88387070c02342db99aa011a108c5f300ba17aa0fdce3d096608440fd82db1e7d0cae6808b3b203501ce039909c864f43244cc917a8147028c04d907a85df118c0e842eba29a0e020ccc04705d615040cc42eb85d6011c0cc80d3029257cc4b490910a9a100401583b285d7034c02382ef05d6057c7fa8eef1f120abc02242ef83320524177832703860c341389596864f424445e909a85df066405580d31a0605240039351203e0bbc17481c31b32424457042efab2e0c34848821505dd0ba6731880100363f9215bc215068a17aa0cccd0302920adc2588199042a069a0ccc149056e12c44b780d31a06011c0cc95f305d6057c10a82e9008a0cfc64d8a2f1882322443a8c9685e73dfc1808f7285d3447c7e48f751dc60abc5f942c784fe0b0215bc14910f2052484882ef0d86129424f82d3056e096c06a802b058b106c49f42b79a0608562f9805d20a9034e0a480d30056011c28e8541042a2f2495a86c3250a426c003925f0533035416e825b856e339210ac149042a12c484882ee842b034c12d870f008e1504361925f05324a1484d80d5000e) (q (ReplayFast.packedGroup 6 0x7cc8cd8fa4815b02740ae8efd1d72016c7b7807b02be02ac0048f95015a039c74140ad9f423e7c0368edf1dfa123401d8087243a023c7ce85730b3e02b47d2849f125202e40878f488173333c83782e5029e1732056c6d70172262204ec15d1dfa3ae402d8dbb02be3b7c7b78db900f602ac246809d007610d40048f9f010e029c036921d011e3e742b980ad013e3e9436b89890b4202e63c1882906a502b61e18fa6813f057401d806d02be127c494807b011e16f41ec83c522f64cf4394809f0c6e12a40be832104f5029e004815d0e3e074204ece8301ce10d47ca408d84024e12043c0bf013e10e203dc15d02be023404e80a706ea01ec25881ef015a021c10f86e32bfe3fd421a85811e663bc401c81b30f461f741c98eee815b112c043c43500be3efa03dc083010e023404e80a700f60dd40af81f706220ee494286ef015a042c2608110815f2d240578a22815b426c2ad8551250a0ee437794010172186c5bd80dd206602b205cc07902522dec61382c0813b0234041808702ba0274942909b083e0dea04ec083010e023404e83d913860904207837500f205740af8441024e1f4438986f1059e02b614d8ff4813b020c4e18079011a0664043815d02be02ac1ec8009078a00ac05684410962074417781270742498c3e8868d1ace008c167809d016a02e42fa81b9044601140ca81cb0456244205cc4050e560402056c08d0056020c4e1808702ba057c84d836106f5029e004808d02ba0f6438f80c9095901ee0ae807a8117136c064407b88c60324177405f85a23f9202acf6f065a3dfa013c5b70421004601394f3004e0044500800b00120f6402f807b0b6a15a4ab2821528fe1b1c136805480f7002402f84b1028e057418880111402002c03d88f704a231c445c407b87b212ac17c874904da1c3c23084df09ba132c8c983bb058201ec2f08d550662181c0458221211a5022045c2bd066a09e4a04407b842206bc11485b904fe498c094405f804e2804005800907b2101402f84b1095605740a384610d020b3c03d82110be606ec0da82c080f705641ec84ab08c20fb48558d67016a487c2f0845280bf101437d8a010b6a08542f6957500ab02340a383ed07b2128c48682cf014a42aa013c011001202ac1ec815f02b607441d484b10996136c26f84610b6a4454363844b07da162c09c81bd17d24db4ae28d668023280400480ab07b206640a4896f07f207441d484b10996136c26e84df0022057c1f6858b037a26ac3a4826d0e1e363c947822117d208e48b9401187f20524a7995750bd9002e22d83d9001653b41fe9083005602dc1cf813d017217048e082988017105c22d801d07b2057c0ad8125022a452c00594d7072a05044ab80d48017056c22083d9229617040af845b005602dc12d82d3058a0352004c3d901a6022c004845b29ae57bc1fe802b016e10640af825a8013002430c80a701a6017c005812f02920154008400b80f6002c00486130c1a186420286f907b201e41e280d3062218244d589491aaa023417586c708c20ebc05284af004e036423281bc812b327c623830317c9017e03d800b0012184c3068619080a1be41ec8079078a029c06983110c12032c28c805f135625246aa808d05d61b1c23082b907460ebc05284af0f2e009c06c8765037a0fd420595c10879017e05380cb00f6002c00486190116034c1888147012a02b402f8110815b057403d80090c26128c1de80e4812b183430c86f900f20f6484e913303ba13942308d55077501ee00580090c32022c05380d306220664225821524ba04bc0ae811100aa032c19f805f06da44cc9694055880a015414b8c4680ab540c3cc886f22121a4460b401196ae0a3c621400b87b201e41e280090e22002c008814d088a002c1ec8079078a00243888011029a1864188806d23824a14084843f221e098416040118016002437c81a701aa096c969805504e1002e00486f9001653d40d380d508b20a141d7839922420152005c0090c3202341dd40098016002430b85870b2203540af815d0aa24704aba83ba8017002404585930b0e164406a815f059e034c1f5829b06c500261ec8079078a034c3a48011012a02b4397807b017600248c984b1087e05741cc837d034d002618891330176001c00580090c22022c06985bd115a426c318864911be0e6418c81b704d101ee1ec8079078a025437d808b00f622b423080f901ad01ee1ec8079078a025437d8311232612ac2588d0b08c201ec49540ad87b201e41e280d30e92004404a86fb01160c4417394e301ba0c840a8864919e6042468580db16f624ac056410987b2136c20391931a3216dc06a40db802202ec1ec8079078a034c3a4809529c60c8c18b843f009a094a02fc05f1d650046008861b20b20fec30080db07b201e41e2800701a61d2448f80ab06aa03c43958109055103c617382c081b70f6403c83c501a61d2437d83fb1a16247c30080ab06aa03c4405807186e60b02008c3d900f20f14069874901160c44500827301b601c4008807b023e0434089910f0242057c046811c8243566468741138c36180482c82c107b201e41e280d320320a02086c0d30422426c969844480f70044679810d16f501c604580db07b201e41e280d30e9209cc500892b004601c46798095015901c604580db1402008c1ec8079078a) (ReplayFast.packedGroup 6 0x6a2031c005007200dc0ae807b00ca06646b78f4c800b016c01c803702ba01ec0328441024e01040af8311000a3b64031941f24c61f441678ef71eb63ab478c80fb033a00d415590e5041a1e8c0638a5280c712340af815d006e01ec0328441024e00e402d80051db20f940048f5d1dee3d6c2b980630b4602141a087e710520d4c17f834a800b016c0ae807b006e01940e8846109be13742588441024e0bbc020815f091a25cc0358d6f24160b94047802305aa572411a809119860b3c0438f0b1dd23ca403180fb0009021e0438ed71dda08341568306810f168c0428ef31e2200d4178408580c6036a02dc039006e057403d80650882049c0af848d00b63d0c76e8efb1ee63dfc6b780fb00c6168c16a80d6800b461c0ce80350009016e01c815d00f606646b78f42807301ec01b806502ba057c01c805b1ee50196020806d07ba023a02dc04107b2123402d808f114e01b409387d11e023b847da91391f75016e1ee8bdd1e02091c7704039806e010403d815d02be12341d180650b62110409380391df63c2c100805b07ca0d0400487e71e1a20a42b9834a80b73c2c77d83a30882066493187d106020ac41678f050abe0dd43784039806e05741d18441024e16c403281cb008201ec0af8311091a00e416b805b06820eac0cc941f24c602149c2808d03e63ca2042ca8f1d32032c52a405b85ae072c3f287e90f021ebc09b81d301f62a3a01cc03702ba0e8c22081270b6201942468f7f00720f941a080090fce3e04414857303fa0d2a01cc1271efe0c047ba83751f1100de03d815d013a016c1ba8085011600dc01c82d11e2a0b5c04f8f7e807300dc0ae8039010a022c053805b015a0b5c6a98d51010e3c02056c03702ba00e4042808b014e016c6d18da1010e3dca01bc08b010a016c1ba809d02ba057c24683e105de237c04880371e020b5c7b94037833e01942d883410fc60ddc76e8efb006e03ec3aa408b80b60dd401c8f62810f0edc043408580b60dd401c8f6300b60dd40ae80851e29021e045917a810b067c02d8375013a057c03d815d06221234030808703323bbc07d8085026e1e0c3d6809f017240ec54380c3015902e681d80c5015b3acc8c58ec8813f17cc11d84490399021e030819f00b602740ae815f091a0f841f482ef11be02440428edd1dc23ba42d8834122a6462a042c03716d1016e01c809d02ba057c246800900aa016c7e28f511dc63c144bc808480b70154044809f001200e404e815d02be02ac24680b9010e016c7758f0f1fce0216030857d0191016e18880ab02be057404e80390012027c02a80890172021c2d5805b1daa3bec78680ad006e15f4217843306863c0474f87d5077203743198f0b04be08040e7405b862202ac0af809d0072002404f8055011202e40438061010a033c03c871f025203bc02d40cf8b5609ac21981d50ff20892064c03701f621541a140879db23d747af80370afa0d0c3ec882f231208f40438424817301ec16a803c815b3b5478680370afa0e9c1a140a7ab220b5c16c8f1280ab027c0048039013a057c03d815d062212340cc903b014e0cb416180b90192033c0568055096208ec221405587724a14a9680551fba2a6c1da40cf9eb60ee47a640c99fbe0ee47dc40b99d920ee475d40ad84d610cc13f8b80814f3d447e38ee31e0a25e475f80610b5603ec1358c1f026d027e004815d01560c4403c8439084a138c270931b00765374043809f014d016e7568eb31d323afc76480370b4a08042bb4039813a057c03d815d015601ac6b78199029e02241b388df00b602b405c83e303ee0f6401c8157025a1ad40d581b90dda413c3444039a42e423c13782750b7e0b540fb83d901920f1414190db04ce413c83b88471e663f947c48ff500720bc2064c00903ee032438f80ce81934144316904f04921d2437f91b3010e0d444ca40b9833225bcae4920307d502b603d815d1ade0f440cc405b82be057403d8d6f029e066446f809106ce0b5404e848d01723bac7c18f0f006e03ec02d83e109623ee42e180630159016e24680091fce15f41a187d50efa04dc02d80471d9502e60ae807b1ade066405c83e10012032435a81f126361082064c15d00f635bc0cc80b907c200241ec80c90e3e3462064c15f02ba01ec6b7814f0332237c05c83e100120ffc2e283e303ee1aec02b80c90df200040ed86850b3503260ae807b1ade02e424f819902be053c46f83d9014902e60ae807b1ade057c0a7819911be0d9c16a806b013a07dc24684b103a2572490585c305ca0b8426e80c901723dcc76e80630b52036e07d80d7a2860d02064c235077649b40d283bf0d0a3c4205cc235012201ac05c8063077649b40d283bf043902e616a80ad1dc216a41a087e30fae02e492d8ed68173253c1f583751ddd02b601b80fb026e1dfc3c087790eaa1f945bf854b033a0d0479282191f75027603d815d02be12347b78efd1dbe03ec05c80c91ade06640568f93013a018c7d081370b521e043f28340813b032403d9217013902b60ae807b019235bc0cc8311015a0f8c1f081bf1f2a03cc74140c982ba01ec7b780b902be3b7c77e80fb091a3d2403081370f061eb40ff83b91dfa48147c940b99dfa0b5416b8d6f1e9102b66dd815f1dbe057477e8f6f1b7201ec24680ad076e0f840cc952d011641bc791917b1e92)))) (q (q (ReplayFast.packedGroup 6 0xc40f780bd00770dd402f401f9a7209fa00cc58d218e3592009c1ef0076004c00c806b0b72486400f85f30bde45fc22483750121007e009803b003221dc18881ef00d64864023808907a216e40f4836b02be0a341178cf302a22dec140871f13090066009803b03de0a24146822f00320f441b383e70622011c13f80f704f60784190801e808f011c8084019817a09fc13e83712075004e01d803100ca004c00c80531f1a57fa029c03b00ae00c403280130032177403c80f90e4e005426b82db010e162c0f7805300da01d4a0186eb091601ec3448309051901ee0f7810b077501b617b82050735014e00989b6803307bc043858b22ee26da009c03100ae00ec03280870b1607bc0818013121e45dc144828d05ce233c30c8748802700ec0f7803100ca021c2c5810300ae0e6416d84310bba33b471a82890662004c871826504ee09d414680ab263e02d404c833900a5004e0f78945033600c4043858b035a040c198925500120e9420c84670032004c04c848a80af00ec0188065010e162c0f7805680cb00ec01881ef07a20194036807b0e4e06640a3848b07a207ea03dc03b07a20194246809280db07bc1e880650f7a12c41e8809280cb07bc1e8858b00af17bc2dc8e34807700c402b803b034e10440bb403b80ae00ec0f7831129ba22bc035808f07a2478c102808101da3aca02bc05707a20204032806d040a03cc73b406d81e63a02032c213041203cc73a40578062015c0f788af00d6023c02080a300f5015e0d383d1038500c60368031051a095c08483d100da07bc01880570242019408f85c502520ec41cc9181075a0c441ca80eb21f6119c0918418823f0424090839700620f4408f828c824307bc084803100ae01b409085c5115d0486084803103de015c1e880d5000a4f0202bc5b707b60f7c1f783fb19da4802018c28d00da04241e8807903de02ec05a8121025616dc679871f0a6a0fdc6768057046204b483f906f00621d22096c3b91c6904ae036812b000a41fc457412b824204241e880d482530d143ae893503ea3632091c3a51169048603c810907a202ec05a81ef00ca0e5c1ed8409024201b483f951882430f64a7a83af035a304208fc07900ae33cc463406d83de042408f806c81b301e406c411f87a201e42db83db0b1a015c06cc3fb0a6a336c21f406d8212047c03683dd000a0c4483f8365051209fc02380d8823f04241e880d50007000c71d411d80ae25140e2410983de0474a968108823b047c09080050213047408f8108824342448ec9518823f42440f783b90b6e17bc2c68e34823b07bc8b081ef00ca424471d411384fe0a22043c3ed010d02fe1ea80e480b702fc09183d900b504463728214821f0fa43de40e5842a06bc21540d18aaa53e205fc3d903ee0e7c02d40b1832240941dd405b80b604f2049c37505d257740604091884a10e41fb804b0b6e577492e80e4811713cc1a386f50a2a05943478369028a4a24aea927f10d221bc3c483150f32024c0c3408380fe0aec72f405f9f7e017c7d34063834e057408b806f06023efa030c079084d00fe1a380cb09de1bd40b283690b5a4aac3c986210c3e1e2480983150e0e193408d4035811a01e42118035067e0c440558c9b1542001439380412906305c01f83cf2ac6238c1d0403f988228bc393828b1746520c60b8c99050e130c0a5868d0566023a01ac15d000a1c9c020806f006a16ec2e1831100c2507c01f8ebe80c301bc2da8fc302be3b8c18885c30d6607bc041901100c60244744802f0da201840cb8979182d01867b88eff1e960a8c07d819f0a8e0184659408386223afc03785c30b7600fe13f8b12806b1c9c037815f006a044401f40358082498c3e882cf006900fe03c84230e4e01bc367815f015600fc1888041073a2fec09d805729ba020c4a28b7b0162037a041d4dd017e022c11c83ff1b7a037a01fc07906221c9c037842300824b4c20e8591212a043c08886cf00ae00fc09d86011d7e4674011808300d655742f78aa704fe034201fc31101ba00fc81d411188ba18f48d5410f80f2251467988812b1d00d67938045006a5072086c0d507a204261c180d482030f6415f40f987b20f12077d3e10781039e1ba8fec81cb0f6409683fb26360e3402b40db80f2100418f40d79e0a0c0478540cf85e63dd2064cfcd1cc60c6c7df40c782d6117c20d40c58056096c20d40c3876622ea05ccfe51f4e0cb47e640ad8b9610aa053c6f908f61c4a04fc519032e21b40c1401b9cc63f9400d8fa6813b10ac0c2919e80f701ec7b9408d800a4762031c31129b90156043815f02ba015403c83110076012c8f082f9078a0fdc1eb94dd03c202342da917f0106018c3da9214811b01e41e283d329ba01e41e283d901661c9a025c087006e021c03c8727062253740258423042a0232025c08700761c9c18891e103c2537413f809d0be605743728b130095027602e8a5f011b0574059408b81564e52043c36d010e39441618e5280d301a4697808e810f0db418d832f1f2502161eb8169070101ee7bf82d11edd018e5bd82c680b70f6449584a3014900e66058a04806b263c0c7400582be057403d803700ca110425881d105de137426f84610072016c002806307ca237c00480851e4a3d345ee8ee11ade482c172803505aa572411a82f119863eea042d21f016a) (ReplayFast.packedGroup 6 0x1c411f83c7089201da044c071049902062ae809d078e084203bc169058101a600383bd00ee46fc2154065801e0c949318e4704661064207800902a500de01b81c28047008c5bd809b0351012e025806480a3003c03c83d1072a1c7c0a081152105001e0078015000d00e6007807900a20a9c3378039079e06e418e860d0de2100c03485b5037900a6014800680fb22ec7d4407b80f2098a03ac41505d901b61e884cc80cf06d4033405f8676017a034c3cf2ad501961f58444803b00741524039879e558a007c06500d20cec01c800f07b21c9c1e983d709ae2a845588ab50e8e0a540228a8902ce0c2451e406987a6003c549406587a6003c031c0ab13ad00e600780ab07a600e44eb405f866e305412789cc8073003c1ec872707a60f5c55a8a9300be2acc1478a6900722a240f1909f16ce011201cc3d3001e2a4c1eb8ab506be017c559828f14d20a2c53b850709b2135c812804510e200e202fc3d907a6003c54983d7156a1c9c1e7824f008a078c544805f2a5e238c552405f801e0f4c54983d7156a0d7c2838787201200e6392861d00a9003e031805f07ae003c12183d901561c9c1e98b1327261e644378039255608dc160828b007e10dc5dc406380be003c1ec872707a62c4c926879910de018c5db92e31721018e1ec83d300be003c589924d0f3221bc393802d1105017e007805f07ae190202fc3d718bd003e05583d7001e326c62f8a4928820a3c8068b710f9208bc1488b1b007e332421b83510c32331c12a817b00af06d4022403fa01a1f243c98b1102e9003e1ec872706d202ac1e984c909a6015c6208a23079a4eeca4d927f0f26316c346803f1896075c007956b18b900fe1b48c4127761e4c3c483d90e4e0f4c1e6949b18b602ac511803f2086018c62e405780be0e9402b405f87b21c9ca41836904be02ac1e984c909a6017c0328a2f182e322464c81d7012e1e4c5aa939302960f2a032c05f07b21c9ca4183690dee059405580cb27760a3c955949b24fe1e4c30f86210d2e1e248098065067a0c54148811b129627e40a589e680cb02ac28384c909a633145238c2f16de32a46c881df029603fc022405f87b21c9ca4183690dee0594055805f00d2032c9dd828f255649fc3c986210d2e1e240358cc5148e30bc5b7952f00c901ae809833d09de257ca31831503d901a612f83d901560f5c5178c97182e3264143958500cb0ccc022405fa9360de40658c9880af0f64055872700ae017c971949b01960764517405f87b21c9c02f828f00c6042c0244063849e07ac02283f10c960d5a02fc3d901562914147810b03d5015e1ec87272906136426b84d300ae01140e48c2105be02c202bc3d90e4e1d1c1ec810b00920a3c0f54055819a059c07e8a3c80a74d7c09987970f2a344c3b28805098a063424e861d0d1a10aa026cfc306ea3f92023d00906be145c39281a115ed00ee06b8f00806f0dd40ae8006806b103c32c402faa06050c64d401f800e4974186401b87a2000a00bcc430d2a2ff2003c007003e005c046805e802f001c1dc801f005e001c01b8727002e08543718ff5021e087c0f780351e2a10d47fe801a802f005c7fb403582be001a017c01f0172001c1dc801f00f2015446d83c4803f001c78a801f006a001439391d91f9a3efc24983011fee08547f2401f800e01040af801f03de4884035802f042e1fd4000402f83de0fcc2cc922500020a74335954e803f001c1db8005070a057c0158f15080210448ec803b07e634e42348e031f7e3bbc7c48e8f1ec6007c07d802f10123fd43d482af04b900ee003800523b210041db8727070a057c78a803b024e11a40158e030036007c7fa403b8056380c7df8fe51e663bbc7c4801f032e0aac7fa86f1059e1b645f0401b9e661aa47774007803603240f3800703f2398a00dc02b1e2a00ec00d8e031cc63f941948fbf008e3fdc200840f082242440738e8f1ec6080c4e087a90f3a06c40718f331da2030c1f940479cc60ca47df8e030056036a01dc58307460304208884e800f1e94aee8007082e565a018cb71051e317a014c3d90029007e873859509ca11ec0a9401980761112001c0010aaa07bc06881a704d20e640018019003e212407a866c803f01e4014907f20de49240504003800215540f7826901a2000c0d3401982fe3c9a009c3d71509000601881ef002600641e8831100020fac04380d90b1a33b41b38047129e0a2442d827e80030a24009800103de489490f830903de00f200cc013000200c40f7801929e2007c912921f062243ec06e807d0386498c9128311024a53c42f98ac501de058200fc057010d0066009803103de007c00c8087088a0a2469c80bd04fd006600f8013006207bc9129263243e2ed4026801906fe17cc00581c30e4e34e40ae81130e5202ca00cc1ef244a487c1a492630e9232fc01a8321034e0064144404da4c607bc912921f00f200041e2841707ae36ac39385f300c61b241848288803f004c000803103de007c2cc804d244a498c90f84110802103c092834906ea0e140328069023a014c69c815d00da153423d92d480a7014c0e1406d800a34e469e85f30b8d01a618881ef017a037c0e1830b000a34e4034872723fa0e6c0f28201022d0196105825880a702f42f98101128a02b43b6401f802600c41448053003e015e1ba830c80a7)) (q (ReplayFast.packedGroup 6 0x1140548a0107de013c0338011004500d6000802f002e1e1c3c7900d10c616b494b8c5f07aa3172019c02f262a34c44d681731692317402281050c1d00c6016805f000200bc0b78017019600545c4949b18be0f5462e806d18960654459865125be300ca03810500322d22016c017067e00c439381970066300c01b802d006a01f201bc05f0002009c0d7821500263ef43478c5e806b00c401688bb006d00b600b833f019600b2019c001002e0cfc065809f098a1262018c05f005600c402d8c4a8063000400b8031000a00bc0cc8c0314861e4c3c4833f019606046659043008a2d24019903301ba00b60168ed08067017c0008af90be6020a018c05f000200bc00b81991806290c3c98789067e032c0c080090016312c0028ccb2086395475f8045169201fc06e834927662be2008c05f287e0ebc0c58011034d00a602f8387005100be00080ab002e032c0c08a23051e27e414889e7005e2924171948d0296252a017c0010156005c511828f13f2510480687c902f6011437d802f12960c24116402f800202ac00b8a23051e27e4a20900d0f9205ec0228349134a0a2c5238429140900b61ba8ebe802f005c0558a2e805300341494017802e0b32012c641061230c200bc017188100661a482cb25aa0c2403a802e802f017c000801700522e241ae8019004a00cc64c8ca1008a0a4414582cb06122b42012c0010052005c00c8c8907aa326c4cb88750516305c0228025174500660368c990c32014200bc05f000200a45c48375005a1d2400c80310be606bc0888027006a020402e82e70026021c032805b0e4e00e400b869505162e02018c05f0e920dd40e180310e4e06640058033800232646208c17048a3222018c001091a468494092a70026011a00cc05f000200a4016874906ea2e24002815d23b21c9c0198019019e00ec020813300961a340298ddf1f86446c01886bf182d014e0008c991882305c2798851060a0114165844e80970004037811706021b5c7de403380be0dd408880351a2e02ca016c05f00020dd45c4818107aa00b4002815d0e4e00cc0888231056e011e5c68c168067017c00091d9207a00640678391176a025418787c9188205ec022402d800240f430c83d506ea00b421280611ace0fec02381c300e600cc1a78c9b0d1e1a443938199182d011e000805f06ea044401380b70e4e00e43478c9a80733ef47e5831b1cc100b602f8375005a014c025402d80be02ec81e861907aa0dd4204894d008e11d402d802d004600e42f981111bfe04fc11340298052007602f8015003900a664d810b19320004085808b0e4e00a409780852a05017e36880018622000202bc37507a2007603c801f01ca0072029c02701a9012603784b10e4d003e1cc892b001e0292023c00f018d00e600780c4806b003c11f4015801e0052018c00f05b900be007836e805b003c23d4021801e12ba00fc00f0789000601c802d0002059c1ae80ab003e1464a20828f051640343cc89f911ea07ac59387c910de43c40ab83bb0062086c3928b3d008e0bd40298b6e803f0a3c5aa400181560084024837507a2001c0ae800102ae105404990b9082203a2000c007025e10dc024835d005e007c03b8001007e023200fc35d000e04bc017879910de0f445178a492876518430e868d0522251437786eb13ce177c00f888107e600d2024c00f06ba059411e81b900f2108c0248a2f1492291c17180cb28821bdc955927f0f26403431087c917420a444f3814b1296520c34c82f50e4e01ac02289b5146901260078079084606e41ae8165067601dc37b851b05160004065944103be4aac93f87930c3e18843c49013062a02245dc82911632052c617948305ea1c9c02280d32645000628d828b06ba08f44bf8c99010a2e8c0248189030e04bc0238c1706d6052c15080010791011e26185a70676508c34c832a8043008455a81570e4e10541e38aa1000e10c40ae90b9040e065c0e18ebd089205a458940218156017c4eb8aa100ae008421b8ab280432a8428b823d0e020a2c0248a770c3a011c02283330042064c54482fb2066296202bc517047a0dd41e78ab3051629dc024861d00420114023c04700ab0154544404786be21c4a3084f30dee058c21d82f511ce1a643e488b70af6011a010c22f15660ccc5448b67213e1c9c069949914021cc4000802300422962024c35f0e4a21a443892a5008900b60558c9700e2331c01c8ab128821e64437835d1036187c0168bb7053e169c80687c90f26404c3c48049136229140448291198a015c58b40718072325c02480ab00e20e1c662405782960d4430c8c2d256e10ec02b4053849e011201cc0ab1526316c03c8c41079a146401c8c5f078e055c211841508621c9c2238053180500e65118955152616b4955927f0f26187c31087892026022462e824f086e00e402280af02f2312a02dc00b00b60dd40034053832e014a046c02d177216b480687c9051e0a4458c8b6f029640cc15a8c2e8113406c31d811a810b40346208c99062600fc5aa40779992317c64d8ab506ba4eec147803f16e101c65228ab1288200fc024406980e2022410a81af01e100760348036801b003c03c842d080a0f54006840f0802029a006c01d001a01c200ec3d5003a01dc044808505810226007808902ed01de0ab80bf021901c600791d90032) (q (ReplayFast.packedGroup 5 0x4b7a002c05f0006015c008400380060f440038ab50002001c00b86910d1e1c9c0cc8a888007001c549805f000e00741af801b0e4e002c55280090022005c3468003001a02a46b381a9084a00841cc892a8007017c0008007001e005c00d8727000a004400180ab003a1a4434689cf139227340a492f306062fe406f80dd020e3ad2007c05f000e004400d8727002a1d2400e835f00162a9400480ab04da003c05489d7001b13c40068f3c801f017c00880151712002403d8d67001e109200dc001000e006c00bc0071526008c00e80ab000e007c30e89d7004a1f248048016804b000400388a300a9007e0008007003e0a44011828f003a56343908a5914d2011405581b513ae228c5b38a3d15122acc9478118803f007c011c35f0039007e00387c920121c8455a401d800e2ad2006c001000e0c0c17e800d147a2a2402c804480371a3c55a401380be00040038ab5152602ac005840513ae2a9455982452b0a2a245ec804480230c4402f8001000e006c0d78215004e004400e84130e4e3f2c7d4868f0d2a065c5518013150d007602f801b004e0854008804902ba017c00d8011004e021cacb8e472266543200dc05f0002001c055831100f2007c00d8aa51526275c19d84f1003a1d2455a828f14d240f432581350e4e0664544829515410076000800701560c4400d8aa513ae2a4c015840515664b7c12286512b0a00660828a89280e011400c8a688037017c000800700f2007c05583110056016c3938a9313ae006c2028ab300861f2c451828b151229dc008800700020c442028ab30156275c00f804d06b603847ba8a690db2501a00dc05f0002001c5498749156a1d1c0b38bb5008900460038010802f51845504011867e2a82006c00706220332003c05f0002005c0089441201a1f24017833b0196001c5c4828b0cbe05ec022800d07aa0d3400d8619004a4aaca4d861d0e4e25140aa83f9170e4ecc01e401b8002005ca20900d0f9200bc19d865f05160a3c3cc886f167a2c9c5b8821b0775003602f8001002e0044a20900d0f9200bc003817b008a0cec32f828b051e2e243c99013001a006c6ad803f00862d7200dcb6f17720c24617400d86ea001e0088079003e001c006802f0302007403b400d805e005c1ae833b28821e64437879320261e2406581650dee4aaca3086210c3e0c54044808c800f0004008802f002e0a3c065810b001a2dc44cb949b000e2cf40a48726801b017c01780170022042c00a828f00f2007ca2087930f1200a4006806916ba54bc16083890089004602f802d005e00c43938005002a0f4400d800900162be462584f1006a4c54a9780331692) (ReplayFast.packedGroup 1 0x311000e2a4c00380630002001c001800507a2101437d871d00262acc393806d154a068c32882450032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33191 : (runProg 6 (evenMask 217) (s33191,get4 s33191 0) p33191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h56 h64 h76 h80 h92 h96 h102 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33191 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3715,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z998,(R Z5104 u96 96),Z998,Z998⟩,⟨(R u102 Z1951 102),(R Z5658 u96 96),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2714 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z165 u12 12),Z4140,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1198 u88 88),Z5244,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2183 u108 108),(R (R Z5785 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2993,(R Z6986 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u65 Z452 65),Z4384,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1424,Z5375,Z1424,Z1424⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6070,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3158,(R (R Z7363 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z724,(R (R (R Z4635 u56 56) u103 103) u120 120),Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5524 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z6414,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3427,(R (R (R Z7713 u44 44) u92 92) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5141 u96 96),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u102 Z1971 102),(R (R Z5689 u56 56) u120 120),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2804,(R Z6730 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z232 65),Z4190,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2230,(R Z5837 u103 103),Z2230,Z2230⟩,⟨Z3021,Z7066,Z3021,Z3021⟩⟩,⟨⟨(R u76 Z499 76),Z4464,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1489 93),Z5421,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z6130,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3233 u64 64),(R (R Z7521 u64 64) u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4692,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1762,(R Z5560 u103 103),Z1762,Z1762⟩,⟨(R u49 Z2577 49),(R (R (R Z6506 u44 44) u92 92) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3493,(R (R Z7750 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3843,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,Z5184,Z1105,Z1105⟩,⟨Z2001,(R (R (R (R Z5728 u56 56) u96 96) u103 103) u120 120),Z2001,Z2001⟩,⟨(R u113 Z2928 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z300,Z4260,Z300,Z300⟩,⟨Z1350,(R Z5319 u103 103),Z1350,Z1350⟩,⟨(R u45 Z2304 45),(R (R Z5865 u56 56) u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3044,Z7147,Z3044,Z3044⟩⟩,⟨⟨(R u76 Z544 76),Z4510,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1507 29),Z5452,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2481 80),Z6200,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3293,(R Z7580 u92 92),Z3293,Z3293⟩⟩,⟨⟨Z926,(R (R Z4720 u56 56) u120 120),Z926,Z926⟩,⟨Z1819,Z5588,Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z6554,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3585,(R Z7795 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1152 24),Z5209,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z2121 109),(R Z5750 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2973,(R (R Z6867 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨(R Z352 u103 103),Z4312,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1401,Z5342,Z1401,Z1401⟩,⟨(R u109 Z2325 109),Z5996,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3079,(R (R Z7258 u44 44) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4550 u96 96),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1565 29),Z5492,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z6352,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3331,(R (R Z7615 u44 44) u108 108),Z3331,Z3331⟩⟩,⟨⟨Z979,(R Z5077 u96 96),Z979,Z979⟩,⟨Z1851,(R Z5629 u103 103),Z1851,Z1851⟩,⟨Z2664,(R (R Z6604 u44 44) u108 108),Z2664,Z2664⟩,⟨Z3642,(R (R Z7820 u44 44) u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1002 24),Z5113,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u102 Z1957 102),(R Z5662 u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2734,Z6680,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z182 76),(R Z4147 u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5254 u56 56) u120 120),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2187,(R (R (R Z5819 u56 56) u103 103) u120 120),Z2187,Z2187⟩,⟨Z2997,(R (R Z7009 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z466,(R (R Z4408 u56 56) u120 120),Z466,Z466⟩,⟨(R Z1437 u12 12),Z5381,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2383 45),Z6084,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3182 u64 64),(R Z7376 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4648 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5529,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z6422 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3452,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5147 u96 96),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u102 Z1975 102),(R (R Z5698 u56 56) u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2828,(R (R Z6741 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z247,Z4208,Z247,Z247⟩,⟨Z1317,Z5296,Z1317,Z1317⟩,⟨Z2235,(R (R Z5848 u56 56) u120 120),Z2235,Z2235⟩,⟨Z3029,(R Z7096 u92 92),Z3029,Z3029⟩⟩,⟨⟨Z504,(R Z4482 u103 103),Z504,Z504⟩,⟨(R u93 Z1493 93),Z5428,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2433 u103 103),Z6138,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3242,(R (R Z7546 u44 44) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4700,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,(R Z5565 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R Z6524 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3500,(R (R Z7769 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3853,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R (R Z5189 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2035,(R Z5733 u96 96),Z2035,Z2035⟩,⟨Z2942,(R Z6831 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u8 Z308 8),Z4268,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1354 u92 92),Z5324,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z5871 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3048,(R (R Z7152 u44 44) u108 108),Z3048,Z3048⟩⟩,⟨⟨(R u76 Z548 76),(R Z4525 u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1531 93),(R (R (R Z5460 u56 56) u96 96) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2496 49),Z6244,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3312 u96 96) u120 120),(R (R Z7590 u44 44) u108 108),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z934,Z5057,Z934,Z934⟩,⟨Z1825,(R Z5598 u96 96),Z1825,Z1825⟩,⟨Z2628,(R Z6568 u64 64),Z2628,Z2628⟩,⟨Z3614,(R (R Z7800 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1161,(R (R Z5218 u56 56) u120 120),Z1161,Z1161⟩,⟨Z2136,(R Z5762 u103 103),Z2136,Z2136⟩,⟨Z2979,(R Z6890 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4338 u103 103),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R Z1407 u92 92),(R Z5352 u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2330 45),Z6008,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3099 u108 108),(R (R Z7272 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4572,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),Z5498,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),(R (R Z6376 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3339,(R Z7631 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z985,Z5085,Z985,Z985⟩,⟨Z1863,Z5636,Z1863,Z1863⟩,⟨Z2674,Z6614,Z2674,Z2674⟩,⟨Z3651,(R (R Z7824 u44 44) u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1006 24),(R Z5127 u96 96),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u102 Z1963 102),Z5669,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2770 102),(R Z6712 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z194,Z4168,Z194,Z194⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5262 u96 96),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2205,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2205,Z2205⟩,⟨Z3006,(R Z7030 u64 64),Z3006,Z3006⟩⟩,⟨⟨(R Z483 u12 12),(R Z4440 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1473 29),(R (R Z5404 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2393 45),(R Z6100 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3199,(R (R Z7380 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z776,(R (R Z4659 u56 56) u120 120),Z776,Z776⟩,⟨Z1736,(R (R (R Z5538 u56 56) u96 96) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z6434,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3460,(R (R Z7732 u64 64) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R Z5169 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1984,(R (R Z5704 u56 56) u120 120),Z1984,Z1984⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6772 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z281,Z4226,Z281,Z281⟩,⟨Z1327,(R (R Z5307 u56 56) u120 120),Z1327,Z1327⟩,⟨(R Z2239 u108 108),Z5852,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3033,Z7105,Z3033,Z3033⟩⟩,⟨⟨Z530,Z4492,Z530,Z530⟩,⟨(R u93 Z1497 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6154,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3254,(R (R Z7550 u44 44) u108 108),Z3254,Z3254⟩⟩,⟨⟨Z906,(R (R Z4709 u56 56) u120 120),Z906,Z906⟩,⟨Z1801,Z5571,Z1801,Z1801⟩,⟨(R u49 Z2591 49),Z6534,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3519,Z7774,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨Z1140,Z5193,Z1140,Z1140⟩,⟨(R (R Z2051 u38 38) u56 56),(R Z5737 u96 96),(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨Z2958,(R (R Z6841 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨Z320,Z4292,Z320,Z320⟩,⟨Z1358,(R Z5332 u103 103),Z1358,Z1358⟩,⟨(R u109 Z2317 109),Z5960,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,(R (R (R Z7157 u44 44) u64 64) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z555,(R Z4531 u96 96),Z555,Z555⟩,⟨(R u93 Z1535 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),(R (R Z6266 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7605 u44 44) u108 108),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z959,(R Z5062 u96 96),Z959,Z959⟩,⟨Z1834,(R (R (R Z5604 u56 56) u96 96) u120 120),Z1834,Z1834⟩,⟨(R Z2649 u56 56),(R (R Z6576 u44 44) u108 108),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3619,Z7808,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1190,Z5223,Z1190,Z1190⟩,⟨(R Z2159 u44 44),(R Z5767 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2985,(R Z6906 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u8 Z366 8),Z4343,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1411 u92 92),(R (R Z5359 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2336 45),(R Z6026 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7291 u64 64),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R Z692 u16 16),Z4588,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6384,Z2522,Z2522⟩,⟨Z3357,(R Z7697 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u24 Z990 24),Z5089,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1869 u108 108),Z5644,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2678,(R Z6627 u64 64),Z2678,Z2678⟩,⟨Z3680,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,Z5135,Z1018,Z1018⟩,⟨(R u102 Z1967 102),(R Z5684 u103 103),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2780 102),(R Z6720 u92 92),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4176 u56 56) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u93 Z1281 93),(R Z5267 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2212 u44 44),(R (R (R Z5833 u56 56) u103 103) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3012,(R (R Z7046 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z495,(R (R Z4454 u56 56) u120 120),Z495,Z495⟩,⟨(R u93 Z1485 93),(R (R Z5413 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),Z6118,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3208,(R (R Z7494 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4679 u56 56) u120 120),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u102 Z1751 102),(R Z5543 u103 103),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2558 113),(R Z6448 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,Z7745,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1088 93),Z5176,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1993,(R Z5714 u96 96),Z1993,Z1993⟩,⟨Z2893,(R Z6805 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4239 u56 56) u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1332,Z5313,Z1332,Z1332⟩,⟨(R u45 Z2298 45),(R (R Z5858 u56 56) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3038,(R (R Z7130 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4500 u56 56) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1502 29),Z5447,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2470 80),(R Z6166 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3260,(R Z7565 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z922,(R (R Z4714 u56 56) u120 120),Z922,Z922⟩,⟨(R Z1814 u103 103),(R (R Z5582 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3566,(R (R Z7778 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),(R (R Z5204 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5744 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2964,Z6858,Z2964,Z2964⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4299 u56 56) u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1369,Z5338,Z1369,Z1369⟩,⟨(R u109 Z2321 109),Z5980,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3067,(R (R Z7220 u44 44) u108 108),Z3067,Z3067⟩⟩,⟨⟨Z564,(R (R (R Z4539 u56 56) u96 96) u120 120),Z564,Z564⟩,⟨(R u29 Z1554 29),(R Z5486 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z6284,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3323,(R Z7611 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z968,Z5070,Z968,Z968⟩,⟨Z1845,Z5614,Z1845,Z1845⟩,⟨(R Z2653 u56 56),Z6592,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3635,(R Z7816 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,Z5232,Z1194,Z1194⟩,⟨Z2172,Z5776,Z2172,Z2172⟩,⟨Z2989,(R Z6958 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z406,(R (R Z4355 u56 56) u120 120),Z406,Z406⟩,⟨Z1417,(R (R (R Z5369 u56 56) u96 96) u120 120),Z1417,Z1417⟩,⟨(R u109 Z2358 109),(R Z6060 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7331 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z696,(R Z4627 u103 103),Z696,Z696⟩,⟨Z1659,(R Z5513 u103 103),Z1659,Z1659⟩,⟨(R u49 Z2526 49),(R Z6400 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3413,(R Z7707 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z5098 u56 56) u120 120),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1894 u38 38),Z5652,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2687 49),(R (R Z6636 u44 44) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3696,(R Z7841 u64 64),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z999,Z5108,Z999,Z999⟩,⟨(R u102 Z1953 102),(R (R (R Z5659 u56 56) u96 96) u120 120),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2719 113),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z175 76),Z4142,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1199 u88 88),Z5245,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2184 u108 108),Z5786,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2994,(R (R Z6994 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨Z455,Z4396,Z455,Z455⟩,⟨Z1426,Z5376,Z1426,Z1426⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6074 u44 44) u108 108),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨(R Z3179 u64 64),(R Z7369 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4636 u56 56) u103 103) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5525,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),Z6416,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3428,(R (R (R Z7714 u44 44) u92 92) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (R Z5144 u56 56) u96 96) u120 120),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u102 Z1972 102),Z5691,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2807,Z6734,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z233 65),Z4192,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),(R Z5291 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2231,(R (R Z5843 u56 56) u120 120),Z2231,Z2231⟩,⟨Z3023,Z7082,Z3023,Z3023⟩⟩,⟨⟨(R u76 Z500 76),Z4468,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1490 93),(R Z5423 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),Z6132,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3234 u64 64),(R (R Z7524 u44 44) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4694 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R (R (R Z6508 u44 44) u92 92) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3495,(R (R Z7751 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1107 24),Z5186,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2002,(R (R Z5729 u96 96) u103 103),Z2002,Z2002⟩,⟨(R u113 Z2933 113),Z6812,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u8 Z302 8),Z4262,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1351,Z5320,Z1351,Z1351⟩,⟨(R u45 Z2305 45),Z5866,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3045,Z7148,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z545 76),Z4512,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1508 29),Z5453,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2482 u108 108),(R (R Z6208 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3296,(R (R (R Z7581 u44 44) u92 92) u108 108),Z3296,Z3296⟩⟩,⟨⟨Z927,Z4724,Z927,Z927⟩,⟨Z1821,(R Z5590 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z6556,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3589,(R (R Z7797 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1154 24),(R Z5211 u96 96),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2122 109),(R Z5751 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2975,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u8 Z354 8),Z4314,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1402,(R Z5344 u103 103),Z1402,Z1402⟩,⟨(R u109 Z2326 109),Z5998,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3080,(R (R Z7265 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4552 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),Z5493,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),(R Z6358 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3333,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z980,(R Z5080 u103 103),Z980,Z980⟩,⟨Z1854,(R Z5630 u103 103),Z1854,Z1854⟩,⟨Z2668,Z6606,Z2668,Z2668⟩,⟨Z3644,(R (R Z7821 u44 44) u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,Z5114,Z1003,Z1003⟩,⟨(R u102 Z1960 102),(R Z5664 u103 103),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z6688 u64 64),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z183,Z4152,Z183,Z183⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5255,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R Z2188 u108 108),(R Z5820 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2998,Z7014,Z2998,Z2998⟩⟩,⟨⟨Z476,Z4412,Z476,Z476⟩,⟨(R Z1439 u12 12),(R (R (R Z5393 u56 56) u103 103) u120 120),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2384 45),Z6092,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3183,(R (R Z7377 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z755 80),Z4652,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1712,Z5530,Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R (R Z6424 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3454,(R (R Z7722 u64 64) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,(R (R Z5153 u56 56) u120 120),Z1042,Z1042⟩,⟨(R u102 Z1976 102),Z5699,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2831,Z6742,Z2831,Z2831⟩⟩,⟨⟨(R u8 Z249 8),(R Z4210 u96 96),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1321,(R (R Z5299 u56 56) u120 120),Z1321,Z1321⟩,⟨(R Z2236 u108 108),(R (R Z5849 u56 56) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3030,Z7099,Z3030,Z3030⟩⟩,⟨⟨Z505,(R Z4483 u103 103),Z505,Z505⟩,⟨(R u93 Z1494 93),Z5429,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z6140,Z2435,Z2435⟩,⟨Z3244,(R (R Z7547 u44 44) u108 108),Z3244,Z3244⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4702,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1791,(R (R Z5568 u56 56) u120 120),Z1791,Z1791⟩,⟨(R u49 Z2588 49),(R Z6526 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3503,Z7771,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1127,Z5190,Z1127,Z1127⟩,⟨(R u8 Z2037 8),(R (R (R Z5734 u56 56) u96 96) u120 120),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2946,(R (R (R Z6832 u44 44) u92 92) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z309 8),(R Z4270 u96 96),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1355 u92 92),Z5325,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2314 109),Z5934,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3049,(R (R Z7154 u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨Z550,(R Z4526 u96 96),Z550,Z550⟩,⟨(R u93 Z1532 93),(R Z5461 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2498 49),(R Z6252 u92 92),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3313 u96 96),Z7597,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨Z936,Z5059,Z936,Z936⟩,⟨Z1828,(R (R Z5600 u96 96) u103 103),Z1828,Z1828⟩,⟨Z2642,Z6570,Z2642,Z2642⟩,⟨Z3615,(R (R Z7801 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,Z5220,Z1167,Z1167⟩,⟨Z2146,(R (R (R Z5764 u56 56) u103 103) u120 120),Z2146,Z2146⟩,⟨Z2982,Z6893,Z2982,Z2982⟩⟩,⟨⟨(R u8 Z360 8),(R Z4339 u103 103),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1408 u92 92),Z5353,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2332 45),Z6012,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R Z7274 u44 44) u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4575 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6378,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3341,(R Z7632 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z986,Z5086,Z986,Z986⟩,⟨(R Z1865 u108 108),Z5637,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2675 u120 120),Z6616,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3656,(R (R Z7825 u44 44) u108 108),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1007 24),Z5131,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u102 Z1964 102),Z5671,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u102 Z2777 102),Z6713,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u1 Z195 1),Z4172,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,(R (R (R Z5264 u56 56) u96 96) u120 120),Z1254,Z1254⟩,⟨Z2209,(R Z5827 u103 103),Z2209,Z2209⟩,⟨Z3007,(R Z7035 u64 64),Z3007,Z3007⟩⟩,⟨⟨(R u76 Z488 76),Z4448,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1476 29),Z5405,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2394 45),Z6102,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3205,(R (R Z7381 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4660 u56 56) u120 120),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R Z1737 u38 38),(R Z5539 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2555 113),Z6436,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,(R (R Z7734 u44 44) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),(R Z5170 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1987,Z5705,Z1987,Z1987⟩,⟨(R (R Z2837 u103 103) u120 120),Z6793,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u102 Z282 102),Z4230,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1328,(R (R Z5308 u56 56) u120 120),Z1328,Z1328⟩,⟨(R Z2240 u108 108),(R (R Z5853 u56 56) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3034,(R (R (R Z7121 u44 44) u92 92) u108 108),Z3034,Z3034⟩⟩,⟨⟨Z531,Z4496,Z531,Z531⟩,⟨(R u93 Z1498 93),Z5442,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6156,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3255,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3255,Z3255⟩⟩,⟨⟨Z907,(R (R Z4710 u56 56) u120 120),Z907,Z907⟩,⟨Z1811,(R (R Z5573 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u113 Z2602 113),Z6536,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3521,(R Z7775 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),Z5195,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z2067 102),(R (R (R Z5739 u56 56) u96 96) u120 120),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2959,(R (R Z6849 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨Z340,Z4296,Z340,Z340⟩,⟨(R Z1359 u92 92),Z5333,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2318 109),Z5968,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3054,(R Z7172 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z556,(R Z4536 u96 96),Z556,Z556⟩,⟨(R u93 Z1536 93),(R Z5481 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2507 113),(R (R Z6268 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,Z7606,Z3318,Z3318⟩⟩,⟨⟨Z960,(R Z5065 u103 103),Z960,Z960⟩,⟨Z1837,(R Z5607 u96 96),Z1837,Z1837⟩,⟨(R Z2650 u56 56),Z6580,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3620,Z7809,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3942 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1191,Z5225,Z1191,Z1191⟩,⟨Z2161,(R (R Z5770 u56 56) u120 120),Z2161,Z2161⟩,⟨Z2986,(R Z6931 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4344,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1412,Z5360,Z1412,Z1412⟩,⟨(R u45 Z2339 45),(R Z6028 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3105,(R (R Z7313 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R Z693 u16 16),(R Z4622 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1594 93),Z5506,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6386,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,(R (R (R Z7698 u44 44) u92 92) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z991,Z5090,Z991,Z991⟩,⟨(R Z1870 u108 108),(R (R Z5647 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2679 u120 120),(R (R Z6630 u44 44) u108 108),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3684,(R (R Z7830 u44 44) u108 108),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1019,Z5136,Z1019,Z1019⟩,⟨(R u102 Z1968 102),(R Z5685 u103 103),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2782 u120 120),Z6723,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4180,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R Z5269 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2214 u44 44),(R (R (R Z5834 u56 56) u103 103) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3016,Z7055,Z3016,Z3016⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4455 u56 56) u120 120),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1486 93),(R (R Z5414 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z6120,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3209,Z7495,Z3209,Z3209⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R Z4680 u56 56) u120 120),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1753,(R (R Z5547 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2574,(R Z6496 u92 92),Z2574,Z2574⟩,⟨Z3488,(R Z7747 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1091,Z5177,Z1091,Z1091⟩,⟨Z1996,(R Z5715 u96 96),Z1996,Z1996⟩,⟨(R u49 Z2895 49),(R Z6807 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4240 u56 56) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1341,Z5314,Z1341,Z1341⟩,⟨(R u45 Z2299 45),(R (R Z5859 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3041,(R (R Z7138 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z541 76),Z4504,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1503 29),Z5448,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2471 80),(R Z6168 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3261,(R Z7566 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z923,(R (R Z4715 u56 56) u120 120),Z923,Z923⟩,⟨Z1815,(R (R Z5583 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2612 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3575,(R (R Z7779 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1146,Z5205,Z1146,Z1146⟩,⟨(R u109 Z2110 109),(R (R (R Z5747 u56 56) u96 96) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2965,Z6861,Z2965,Z2965⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4300 u56 56) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1370,Z5339,Z1370,Z1370⟩,⟨(R u109 Z2322 109),(R Z5986 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7240 u92 92),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R Z4540 u56 56) u96 96) u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1555 29),(R Z5487 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z6286,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,(R (R Z7612 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z969,Z5071,Z969,Z969⟩,⟨Z1847,Z5615,Z1847,Z1847⟩,⟨(R Z2654 u56 56),Z6596,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3637,(R Z7817 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,Z4130,Z139,Z139⟩,⟨(R Z1195 u88 88),(R Z5236 u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2179,(R (R Z5779 u56 56) u120 120),Z2179,Z2179⟩,⟨Z2990,(R Z6970 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4356 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1418,(R Z5370 u96 96),Z1418,Z1418⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6062,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7346 u44 44) u92 92) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4628 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5514,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6408 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3417,(R Z7709 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u24 Z995 24),Z5099,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z5653 u96 96),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u49 Z2693 49),(R (R Z6640 u44 44) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3707,(R Z7842 u64 64),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1000 24),(R (R Z5111 u56 56) u120 120),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u102 Z1954 102),(R Z5660 u96 96),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2720 113),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z176 76),Z4144,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1200,(R Z5247 u96 96),Z1200,Z1200⟩,⟨(R Z2185 u108 108),Z5787,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2995,(R (R Z7002 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨Z459,(R (R Z4406 u56 56) u120 120),Z459,Z459⟩,⟨Z1431,(R (R Z5378 u56 56) u120 120),Z1431,Z1431⟩,⟨(R u109 Z2365 109),(R (R Z6076 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3180 u64 64),(R (R Z7370 u44 44) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4640 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5526,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z6418,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3430,(R (R (R Z7715 u44 44) u92 92) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨(R Z1039 u92 92),(R Z5145 u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u102 Z1973 102),Z5692,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2809 u56 56),Z6735,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z4194,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,(R (R Z5294 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2232,Z5844,Z2232,Z2232⟩,⟨Z3026,(R (R Z7088 u44 44) u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u76 Z501 76),(R Z4470 u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1491 93),Z5424,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z6134,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3235 u64 64),(R (R Z7532 u44 44) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4695 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R Z5563 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2579 49),(R Z6512 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3496,(R (R Z7752 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3850,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1108 24),(R (R Z5187 u56 56) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2003,(R (R Z5730 u96 96) u103 103),Z2003,Z2003⟩,⟨(R u113 Z2934 113),(R Z6817 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z304 8),Z4264,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1352,Z5321,Z1352,Z1352⟩,⟨(R u45 Z2306 45),(R (R Z5869 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3046,Z7150,Z3046,Z3046⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4522 u96 96) u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1509 29),(R (R Z5456 u96 96) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z6224,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3302,(R Z7582 u92 92),Z3302,Z3302⟩⟩,⟨⟨Z932,Z4728,Z932,Z932⟩,⟨Z1822,Z5593,Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z6564,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3591,(R (R Z7798 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1155 24),(R Z5214 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2128 109),(R Z5752 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2976,(R Z6873 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4322,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1404,(R (R Z5348 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u109 Z2328 109),(R (R Z6002 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3083,Z7269,Z3083,Z3083⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4564,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),(R Z6360 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3335,(R Z7622 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z981,Z5081,Z981,Z981⟩,⟨Z1857,(R Z5631 u103 103),Z1857,Z1857⟩,⟨Z2669,Z6608,Z2669,Z2669⟩,⟨Z3647,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,(R Z5116 u96 96),Z1004,Z1004⟩,⟨(R u102 Z1961 102),Z5666,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u102 Z2768 102),Z6696,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u76 Z187 76),(R Z4159 u103 103),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5260 u96 96) u103 103),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2189,(R Z5821 u103 103),Z2189,Z2189⟩,⟨Z2999,(R Z7015 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z478,Z4420,Z478,Z478⟩,⟨(R u29 Z1468 29),(R (R Z5399 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2385 45),Z6096,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3195,(R (R Z7378 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z758 80),Z4656,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1727,Z5531,Z1727,Z1727⟩,⟨(R u113 Z2552 113),Z6428,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,(R (R Z7726 u64 64) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1065,(R Z5165 u103 103),Z1065,Z1065⟩,⟨Z1980,(R (R Z5702 u56 56) u120 120),Z1980,Z1980⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6747 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z258 8),Z4216,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1322,Z5302,Z1322,Z1322⟩,⟨(R Z2237 u108 108),Z5850,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3031,(R (R Z7100 u44 44) u108 108),Z3031,Z3031⟩⟩,⟨⟨Z510,Z4486,Z510,Z510⟩,⟨(R u93 Z1495 93),(R Z5432 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6142 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3245,(R (R Z7548 u44 44) u108 108),Z3245,Z3245⟩⟩,⟨⟨Z883,Z4704,Z883,Z883⟩,⟨Z1799,Z5569,Z1799,Z1799⟩,⟨(R u49 Z2589 49),(R Z6528 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3505,Z7772,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3855,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,Z5191,Z1138,Z1138⟩,⟨(R u8 Z2039 8),(R Z5735 u96 96),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2952,(R Z6833 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u8 Z310 8),(R Z4272 u96 96),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1356 u92 92),Z5326,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2315 109),Z5954,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3050,(R (R Z7155 u44 44) u108 108),Z3050,Z3050⟩⟩,⟨⟨Z551,(R Z4527 u96 96),Z551,Z551⟩,⟨(R u93 Z1533 93),(R Z5462 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2499 49),Z6258,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z7598 u44 44) u108 108),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z957,Z5060,Z957,Z957⟩,⟨Z1830,(R Z5601 u96 96),Z1830,Z1830⟩,⟨Z2644,Z6572,Z2644,Z2644⟩,⟨Z3616,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1186,Z5221,Z1186,Z1186⟩,⟨Z2156,(R Z5765 u103 103),Z2156,Z2156⟩,⟨Z2983,(R (R Z6894 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z4340 u103 103),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R Z1409 u92 92),(R Z5355 u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2333 45),Z6016,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7275 u44 44) u108 108),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4576 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),(R (R Z5503 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2520 113),Z6379,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3351,(R Z7689 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z988,Z5087,Z988,Z988⟩,⟨(R Z1866 u108 108),(R (R Z5639 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2676 u120 120),Z6620,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3668,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1008 24),Z5133,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u102 Z1965 102),(R Z5680 u103 103),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2778,Z6717,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4174 u56 56) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1255 29),(R Z5265 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2210 u44 44),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3009,(R Z7036 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R u76 Z489 76),Z4452,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1483 29),(R (R Z5408 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),Z6108,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3206,(R (R (R Z7382 u44 44) u64 64) u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u80 Z807 80),Z4672,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u102 Z1749 102),(R Z5540 u96 96),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2556 113),Z6440,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,(R (R Z7741 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1989,Z5707,Z1989,Z1989⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6799 u44 44) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u102 Z283 102),Z4236,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1329,(R (R Z5309 u56 56) u120 120),Z1329,Z1329⟩,⟨Z2241,Z5854,Z2241,Z2241⟩,⟨Z3035,(R Z7124 u92 92),Z3035,Z3035⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4498 u56 56) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1499 93),(R Z5443 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6160,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3258,(R Z7556 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z920,(R (R Z4711 u56 56) u120 120),Z920,Z920⟩,⟨(R Z1812 u103 103),(R (R Z5577 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),Z6538,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3555,(R (R Z7776 u44 44) u108 108),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),Z5196,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5740 u96 96),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2962,(R (R Z6856 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨Z343,(R (R Z4297 u56 56) u120 120),Z343,Z343⟩,⟨Z1360,(R (R Z5336 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2319 109),Z5974,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3056,(R (R Z7181 u44 44) u108 108),Z3056,Z3056⟩⟩,⟨⟨Z557,(R (R (R Z4537 u56 56) u96 96) u120 120),Z557,Z557⟩,⟨(R Z1552 u96 96),(R (R (R Z5484 u56 56) u103 103) u120 120),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 Z2508 113),Z6272,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,Z7607,Z3319,Z3319⟩⟩,⟨⟨Z962,Z5066,Z962,Z962⟩,⟨(R Z1840 u44 44),Z5610,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2651 u56 56),Z6586,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3632,(R Z7811 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4122,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1192,(R Z5227 u103 103),Z1192,Z1192⟩,⟨Z2170,Z5772,Z2170,Z2170⟩,⟨Z2987,(R Z6948 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4353 u56 56) u120 120),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1414,Z5362,Z1414,Z1414⟩,⟨(R u109 Z2356 109),Z6030,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7318,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4623 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1595 93),Z5507,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),Z6392,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,(R (R (R Z7705 u44 44) u92 92) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z992,(R Z5091 u96 96),Z992,Z992⟩,⟨Z1871,(R (R Z5648 u56 56) u120 120),Z1871,Z1871⟩,⟨(R Z2680 u120 120),(R (R Z6632 u44 44) u108 108),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3688,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,Z5137,Z1025,Z1025⟩,⟨(R u102 Z1969 102),(R Z5686 u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2787,(R (R Z6724 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),Z4184,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2215,(R Z5835 u103 103),Z2215,Z2215⟩,⟨Z3017,(R Z7057 u92 92),Z3017,Z3017⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4456 u56 56) u120 120),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1487 93),Z5416,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R Z6126 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3211,(R Z7500 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4684,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1755 102),Z5548,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2575,(R Z6500 u92 92),Z2575,Z2575⟩,⟨Z3489,(R (R Z7748 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R (R Z5179 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1999,(R Z5716 u96 96),Z1999,Z1999⟩,⟨(R u113 Z2921 113),Z6808,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4250,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1342,Z5315,Z1342,Z1342⟩,⟨(R u45 Z2302 45),(R (R Z5863 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3042,(R Z7144 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z542 76),Z4507,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1504 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2476 80),Z6180,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3263,(R Z7578 u92 92),Z3263,Z3263⟩⟩,⟨⟨Z924,(R (R Z4716 u56 56) u120 120),Z924,Z924⟩,⟨(R Z1817 u103 103),Z5584,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),Z6546,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3581,(R (R Z7780 u44 44) u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1147 u88 88),Z5207,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2115 109),(R (R (R Z5748 u56 56) u96 96) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2968,(R Z6862 u64 64),Z2968,Z2968⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4304,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1380,Z5340,Z1380,Z1380⟩,⟨(R u109 Z2323 109),(R Z5988 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R (R Z7241 u44 44) u92 92) u108 108),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4545 u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1556 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),Z6288,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,(R (R Z7613 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z970,Z5073,Z970,Z970⟩,⟨Z1848,(R Z5625 u103 103),Z1848,Z1848⟩,⟨Z2662,(R Z6600 u64 64),Z2662,Z2662⟩,⟨Z3639,(R (R Z7818 u44 44) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,Z4131,Z141,Z141⟩,⟨(R Z1196 u88 88),Z5240,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2180,(R (R Z5783 u56 56) u120 120),Z2180,Z2180⟩,⟨Z2991,(R Z6984 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z440 65),Z4376,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1420,(R Z5371 u96 96),Z1420,Z1420⟩,⟨(R u109 Z2361 109),Z6064,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7355 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z714,(R Z4632 u103 103),Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5517 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z6410,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3422,(R (R Z7711 u64 64) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u24 Z996 24),Z5101,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z5655 u96 96) u103 103),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u113 Z2708 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3708,(R Z7847 u64 64),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1001 24),Z5112,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u102 Z1956 102),(R Z5661 u96 96),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2731,Z6660,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z181 76),(R Z4146 u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5250 u103 103),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R Z2186 u108 108),Z5788,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2996,(R Z7008 u64 64),Z2996,Z2996⟩⟩,⟨⟨Z465,(R (R Z4407 u56 56) u120 120),Z465,Z465⟩,⟨(R Z1434 u12 12),Z5380,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2382,Z6080,Z2382,Z2382⟩,⟨(R Z3181 u64 64),Z7375,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4643 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5528 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6420,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3451,(R (R (R Z7716 u44 44) u92 92) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3795,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5146 u96 96),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u102 Z1974 102),(R (R Z5694 u56 56) u120 120),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2810 u56 56),Z6740,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z244,Z4206,Z244,Z244⟩,⟨Z1307,Z5295,Z1307,Z1307⟩,⟨Z2233,(R (R Z5847 u56 56) u120 120),Z2233,Z2233⟩,⟨Z3028,Z7089,Z3028,Z3028⟩⟩,⟨⟨Z502,Z4476,Z502,Z502⟩,⟨(R u93 Z1492 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2424 109),Z6136,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3237,(R (R Z7539 u44 44) u108 108),Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4696 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1788,(R Z5564 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2586 49),(R Z6520 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3498,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3852,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1111 24),(R (R Z5188 u56 56) u120 120),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2030,(R (R Z5731 u96 96) u103 103),Z2030,Z2030⟩,⟨(R u113 Z2939 113),(R Z6829 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u8 Z305 8),Z4266,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1353,(R (R Z5323 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u45 Z2312 45),(R (R Z5870 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3047,(R Z7151 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4523 u96 96) u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1510 29),(R Z5457 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2494 49),Z6228,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3311 u120 120),(R (R Z7587 u64 64) u92 92),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z933,Z4732,Z933,Z933⟩,⟨Z1824,(R (R Z5594 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2626,(R Z6566 u64 64),Z2626,Z2626⟩,⟨Z3613,(R (R Z7799 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1158 24),Z5215,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2133,(R Z5761 u103 103),Z2133,Z2133⟩,⟨Z2978,(R Z6883 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u8 Z357 8),(R Z4326 u96 96),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1406,Z5349,Z1406,Z1406⟩,⟨Z2329,(R (R Z6004 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3089,(R Z7271 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4568,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),Z5496,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),(R (R Z6374 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3337,(R Z7626 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z983,(R (R Z5084 u56 56) u120 120),Z983,Z983⟩,⟨Z1860,(R (R Z5634 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2670,Z6612,Z2670,Z2670⟩,⟨Z3649,(R (R Z7823 u44 44) u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,(R (R Z5123 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u102 Z1962 102),(R (R Z5668 u56 56) u120 120),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2769,(R Z6700 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z190 u72 72),Z4164,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5261 u96 96),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2203,(R Z5822 u103 103),Z2203,Z2203⟩,⟨Z3005,(R (R (R Z7021 u44 44) u64 64) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R Z480 u12 12),Z4432,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1472 29),Z5401,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2386 45),(R Z6098 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3197,(R (R Z7379 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4658 u56 56) u120 120),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1735 u38 38),(R Z5535 u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2553 113),Z6432,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,(R (R Z7731 u64 64) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1983,(R (R Z5703 u56 56) u120 120),Z1983,Z1983⟩,⟨(R Z2835 u120 120),Z6766,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4224 u103 103),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1323,(R (R Z5303 u56 56) u120 120),Z1323,Z1323⟩,⟨(R Z2238 u108 108),Z5851,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3032,Z7101,Z3032,Z3032⟩⟩,⟨⟨Z512,Z4488,Z512,Z512⟩,⟨(R u93 Z1496 93),(R Z5435 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6148,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3246,(R (R Z7549 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨Z905,Z4708,Z905,Z905⟩,⟨Z1800,Z5570,Z1800,Z1800⟩,⟨(R u49 Z2590 49),(R (R Z6532 u64 64) u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3506,Z7773,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z87,Z3857,Z87,Z87⟩,⟨Z1139,Z5192,Z1139,Z1139⟩,⟨(R u8 Z2048 8),(R Z5736 u96 96),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2953,(R (R Z6838 u64 64) u92 92),Z2953,Z2953⟩⟩,⟨⟨Z318,Z4288,Z318,Z318⟩,⟨(R Z1357 u92 92),Z5328,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2316 109),Z5958,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3051,(R (R Z7156 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z554,(R Z4530 u96 96),Z554,Z554⟩,⟨(R u93 Z1534 93),(R Z5463 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),Z6260,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3315 u96 96) u120 120),(R Z7604 u64 64),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨Z958,Z5061,Z958,Z958⟩,⟨Z1831,(R Z5603 u96 96),Z1831,Z1831⟩,⟨Z2648,(R (R Z6574 u44 44) u108 108),Z2648,Z2648⟩,⟨Z3618,(R Z7807 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1187,Z5222,Z1187,Z1187⟩,⟨(R Z2157 u44 44),(R Z5766 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2984,(R Z6900 u64 64),Z2984,Z2984⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4342,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R Z1410 u92 92),Z5357,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2335 45),Z6024,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z671,Z4584,Z671,Z671⟩,⟨(R u93 Z1592 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z6380,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3352,(R (R (R Z7690 u44 44) u92 92) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z989,Z5088,Z989,Z989⟩,⟨(R Z1868 u108 108),(R (R Z5643 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2677 u120 120),(R Z6625 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3670,(R (R Z7828 u44 44) u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1009,(R (R Z5134 u56 56) u120 120),Z1009,Z1009⟩,⟨(R u102 Z1966 102),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u102 Z2779 102),Z6718,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4175 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1278,(R Z5266 u96 96),Z1278,Z1278⟩,⟨(R Z2211 u44 44),(R (R (R Z5832 u56 56) u103 103) u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3011,(R Z7042 u92 92),Z3011,Z3011⟩⟩,⟨⟨Z491,(R (R Z4453 u56 56) u120 120),Z491,Z491⟩,⟨(R u93 Z1484 93),(R (R Z5412 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2396 45),Z6114,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3207,(R Z7490 u92 92),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4677 u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u102 Z1750 102),(R Z5541 u96 96),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2557 113),Z6444,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,Z7743,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3822,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),Z5175,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1990,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1990,Z1990⟩,⟨(R Z2839 u103 103),Z6800,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z290,(R (R Z4238 u56 56) u120 120),Z290,Z290⟩,⟨Z1330,Z5310,Z1330,Z1330⟩,⟨(R u45 Z2297 45),(R (R Z5857 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3037,(R Z7126 u92 92),Z3037,Z3037⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4499 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1501 29),(R Z5446 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6164,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3259,(R Z7560 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z921,(R (R Z4712 u56 56) u120 120),Z921,Z921⟩,⟨(R Z1813 u103 103),(R (R Z5581 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),Z6540,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3564,(R (R Z7777 u44 44) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),(R Z5197 u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2083,(R (R (R Z5743 u56 56) u96 96) u120 120),Z2083,Z2083⟩,⟨Z2963,Z6857,Z2963,Z2963⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4298 u56 56) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1368,Z5337,Z1368,Z1368⟩,⟨(R u109 Z2320 109),Z5976,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3061,(R (R Z7208 u44 44) u108 108),Z3061,Z3061⟩⟩,⟨⟨Z558,(R (R (R Z4538 u56 56) u96 96) u120 120),Z558,Z558⟩,⟨Z1553,(R Z5485 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z6280,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3320,Z7608,Z3320,Z3320⟩⟩,⟨⟨Z967,(R (R Z5069 u56 56) u120 120),Z967,Z967⟩,⟨(R Z1844 u44 44),(R (R Z5613 u56 56) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2652,Z6588,Z2652,Z2652⟩,⟨Z3633,(R Z7814 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,(R (R Z5231 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2171,(R (R Z5775 u56 56) u120 120),Z2171,Z2171⟩,⟨Z2988,Z6953,Z2988,Z2988⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4354 u56 56) u120 120),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1415,(R Z5368 u96 96),Z1415,Z1415⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6048,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7325 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4624 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5508,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z6396,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3395,(R Z7706 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z993,Z5095,Z993,Z993⟩,⟨(R u45 Z1885 45),(R (R Z5649 u56 56) u120 120),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2682 49),(R (R Z6634 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3691,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3769,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1031,(R Z5138 u96 96),Z1031,Z1031⟩,⟨(R u102 Z1970 102),Z5688,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2801,Z6725,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z227 65),Z4188,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),Z5275,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2229,(R Z5836 u103 103),Z2229,Z2229⟩,⟨Z3018,(R (R Z7061 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z498 76),Z4463,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1488 93),Z5419,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R Z6128 u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3228,(R (R (R Z7515 u44 44) u92 92) u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4687,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1756 102),Z5549,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2576 49),(R Z6504 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3491,(R (R Z7749 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1096 24),(R (R Z5183 u56 56) u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2000,(R (R Z5725 u96 96) u103 103),Z2000,Z2000⟩,⟨(R u113 Z2927 113),Z6810,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4254,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1343,(R Z5316 u96 96),Z1343,Z1343⟩,⟨(R u45 Z2303 45),(R (R Z5864 u56 56) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3043,(R (R Z7145 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z543 76),Z4508,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1506 29),Z5451,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2477 80),(R Z6192 u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3291,(R Z7579 u92 92),Z3291,Z3291⟩⟩,⟨⟨Z925,(R (R Z4719 u56 56) u120 120),Z925,Z925⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z6548,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3582,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z5208,Z1148,Z1148⟩,⟨(R u109 Z2116 109),(R (R (R Z5749 u56 56) u96 96) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2970,(R (R Z6863 u44 44) u108 108),Z2970,Z2970⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4308,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1382,(R Z5341 u96 96),Z1382,Z1382⟩,⟨(R u109 Z2324 109),Z5992,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7250 u44 44) u108 108),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4547 u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1557 29),Z5491,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),(R Z6292 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R (R Z7614 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z971,Z5076,Z971,Z971⟩,⟨Z1850,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1850,Z1850⟩,⟨Z2663,(R (R Z6602 u44 44) u108 108),Z2663,Z2663⟩,⟨Z3641,(R (R Z7819 u44 44) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4136,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1197 u88 88),(R (R Z5243 u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2182,(R (R Z5784 u56 56) u120 120),Z2182,Z2182⟩,⟨Z2992,(R (R (R Z6985 u44 44) u92 92) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),(R Z4378 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1422,(R Z5372 u96 96),Z1422,Z1422⟩,⟨(R u109 Z2362 109),Z6068,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7362,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z722,(R (R (R Z4633 u56 56) u103 103) u120 120),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5521 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z6412,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3424,(R (R (R Z7712 u44 44) u92 92) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z997,Z5103,Z997,Z997⟩,⟨(R u109 Z1917 109),(R Z5656 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2713 113),(R (R Z6646 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3710,(R Z7852 u64 64),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33191 ok33191)
