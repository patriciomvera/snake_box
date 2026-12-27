import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s23857 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 900818886352986164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594819598) (lf 131953475846196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443449555) (lf 101166882258980) (lf 16443449555) (lf 16443449555)) (lf 139104933028069)) (node (node (lf 80396297311661228071944203) (lf 16107724912) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 135802102669463) (lf 139646433230912) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 114362363281476) (lf 6510321741) (lf 6510321741)) (lf 1121531563521933496)) (node (node (lf 12282159239) (lf 12214255632) (lf 12282159239) (lf 12282159239)) (node (lf 175926223028284) (lf 9372062999808240975958) (lf 175926223028284) (lf 175926223028284)) (lf 16577798375) (lf 3162407)) (node (node (lf 15637815463) (lf 136350985551916) (lf 15637815463) (lf 15637815463)) (node (lf 128106595147913) (lf 9002947931467330224136) (lf 128106595147913) (lf 128106595147913)) (lf 130307497500845) (lf 3408241))) (node (node (node (lf 872488965) (lf 963870386754863158) (lf 872488965) (lf 872488965)) (node (lf 11879702701) (lf 1144014369366474806) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 118758396592166) (lf 48934106488855) (lf 48934106488855)) (lf 69827109511255)) (node (node (lf 13758472325) (lf 131952334995552) (lf 13758472325) (lf 13758472325)) (node (lf 499739) (lf 963880277863219272) (lf 499739) (lf 499739)) (node (lf 843877) (lf 135253889826896) (lf 843877) (lf 843877)) (lf 139105000128748)) (node (node (lf 1548429) (lf 1117004865827602448) (lf 1548429) (lf 1548429)) (node (lf 13758963909) (lf 96768030105636) (lf 13758963909) (lf 13758963909)) (lf 132506789404873) (lf 3391803)) (node (node (lf 1044936280432230536) (lf 7527091332868290822190) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13758980235) (lf 11812306956) (lf 13758980235) (lf 13758980235)) (lf 140203907735727) (lf 3473789))) (node (node (node (lf 11074183301) (lf 6442999872) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 138550679928886) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 13960085584) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905775440055)) (node (node (lf 1225023080250851340) (lf 1144050655733727352) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 2056371) (lf 9298122895628379537484) (lf 2056371) (lf 2056371)) (lf 8929278100447367282850) (lf 3162371)) (node (node (lf 1351717) (lf 783720899605282860) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 16846274670) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16040960235) (lf 3211591)) (node (node (lf 59926403964941) (lf 131953073193006) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 12349194254) (lf 130306155323589) (lf 130306155323589)) (lf 1657386792527921232) (lf 1597456))) (node (node (node (lf 10134610055) (lf 963882481382768716) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 1080976068271767616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136354006221000) (lf 13960151120) (lf 136354006221000) (lf 136354006221000)) (lf 66528440393833)) (node (node (lf 1243022085866012676) (lf 900815587817930768) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1564735) (lf 139652339056726) (lf 1564735) (lf 1564735)) (lf 15906676933) (lf 3211535)) (node (node (lf 10847144912193109418018) (lf 9297978762848117375020) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933703852101) (lf 936845488643768328) (lf 48933703852101) (lf 48933703852101)) (lf 68726792233005) (lf 3440993)) (node (node (lf 130304812884133) (lf 12080119860) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750363153) (lf 118757188632596) (lf 53331750363153) (lf 53331750363153)) (lf 16443662515) (lf 107213927219244)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (node (lf 105015240155303) (lf 1080962874132398132) (lf 105015240155303) (lf 105015240155303)) (node (lf 16443400341) (lf 11812503588) (lf 16443400341) (lf 16443400341)) (lf 136905641205941)) (node (node (lf 11476787339) (lf 16912449603) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925158) (lf 1144050653250650176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 7969930297422576746566) (lf 6510338135) (lf 6510338135)) (lf 1121530463204868280)) (node (node (lf 1543675913) (lf 109955995140112) (lf 1543675913) (lf 1543675913)) (node (lf 581699) (lf 1144050653250650208) (lf 581699) (lf 581699)) (lf 16040911015) (lf 3326247)) (node (node (lf 11879620745) (lf 1116987273641721900) (lf 11879620745) (lf 11879620745)) (node (lf 119310502109321) (lf 118756383326216) (lf 119310502109321) (lf 119310502109321)) (lf 8855504637150434525356) (lf 3228021))) (node (node (node (lf 1409392645) (lf 1135007172595253302) (lf 1409392645) (lf 1409392645)) (node (lf 131953275027628) (lf 9298059833138968330294) (lf 131953275027628) (lf 131953275027628)) (node (lf 103366625961301253300994070) (lf 114361558761552) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 69826975260759)) (node (node (lf 25839664226315) (lf 136347495694403) (lf 25839664226315) (lf 25839664226315)) (node (lf 516123) (lf 1144024264971386952) (lf 516123) (lf 516123)) (lf 1990885) (lf 2089087)) (node (node (lf 1826967) (lf 786448) (lf 1826967) (lf 1826967)) (node (lf 13490495621) (lf 138005085290612) (lf 13490495621) (lf 13490495621)) (lf 136905372803301) (lf 3408193)) (node (node (lf 3020251147) (lf 9371765740242601426990) (lf 3020251147) (lf 3020251147)) (node (lf 44535388872717) (lf 972878683977744396) (lf 44535388872717) (lf 44535388872717)) (lf 9372026984762366017710) (lf 3383707))) (node (node (node (lf 2617319431) (lf 136347495456832) (lf 2617319431) (lf 2617319431)) (node (lf 11363716799950764785700) (lf 1080963973644025910) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 53332287348809) (lf 15570698344) (lf 53332287348809) (lf 53332287348809)) (lf 135805995245751)) (node (node (lf 1543675923) (lf 783720896249823248) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 1135019264605683788) (lf 4362575925) (lf 4362575925)) (lf 7047258181) (lf 3416479)) (node (node (lf 10773348927598900822020) (lf 7379508371979579588652) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035945575395639430) (lf 828739306377019400) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040943787) (lf 3457357)) (node (node (lf 11068532857727317475340) (lf 963865984212058158) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062963875027697860) (lf 792716007721582612) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 132507192074417) (lf 131952334995472))) (node (node (node (lf 13355901063) (lf 1080976071694614604) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 14362001472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761883) (lf 1108013064030961768) (lf 761883) (lf 761883)) (lf 1693419988264583256)) (node (node (lf 12147925125) (lf 1135002771930857488) (lf 12147925125) (lf 12147925125)) (node (lf 4228309039) (lf 17046683744) (lf 4228309039) (lf 4228309039)) (lf 15369543845) (lf 3358995)) (node (node (lf 11745419399) (lf 1080958476085624876) (lf 11745419399) (lf 11745419399)) (node (lf 48933166948361) (lf 1107986672530669576) (lf 48933166948361) (lf 48933166948361)) (lf 132507057873069) (lf 3539297)) (node (node (lf 8707655931444491223180) (lf 1144013269854847028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178579145) (lf 891809493309505558) (lf 132505178579145) (lf 132505178579145)) (lf 2007157) (lf 819750800632234030)))) (node (node (node (node (lf 1335431) (lf 1116991671687995444) (lf 1335431) (lf 1335431)) (node (lf 131403384971407) (lf 9372026952319524274228) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443285653) (lf 118758262374436) (lf 16443285653) (lf 16443285653)) (lf 16980549813)) (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 9298077857433082495048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 118760544075846) (lf 1827031) (lf 1827031)) (lf 2089211)) (node (node (lf 153933104447496) (lf 138546787123216) (lf 153933104447496) (lf 153933104447496)) (node (lf 1630403) (lf 16845438984) (lf 1630403) (lf 1630403)) (lf 1908841) (lf 3359023)) (node (node (lf 12416589961) (lf 9372062976718496792620) (lf 12416589961) (lf 12416589961)) (node (lf 128107668906121) (lf 828740406157099020) (lf 128107668906121) (lf 128107668906121)) (lf 1957999) (lf 3506553))) (node (node (node (lf 4630683653) (lf 109955995164736) (lf 4630683653) (lf 4630683653)) (node (lf 7717953587) (lf 8855355989767643299894) (lf 7717953587) (lf 7717953587)) (node (lf 135804250415303) (lf 1507504) (lf 135804250415303) (lf 135804250415303)) (lf 69826975031351)) (node (node (lf 11745222791) (lf 139648916504672) (lf 11745222791) (lf 11745222791)) (node (lf 1564861) (lf 117661435084876) (lf 1564861) (lf 1564861)) (lf 1990887) (lf 14093884496544365527102)) (node (node (lf 303139) (lf 17046683664) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 2056376) (lf 1630279) (lf 1630279)) (lf 16712016101) (lf 3522881)) (node (node (lf 11745468587) (lf 1116988373153087534) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 7969930265536739541004) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1144045712696983726) (lf 3539327))) (node (node (node (lf 4764852231) (lf 963880284506996808) (lf 4764852231) (lf 4764852231)) (node (lf 134702591025331) (lf 9298276005921082507318) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120901719) (lf 16376004724) (lf 8120901719) (lf 8120901719)) (lf 135805189939383)) (node (node (lf 12013707411) (lf 11543085072) (lf 12013707411) (lf 12013707411)) (node (lf 8389107765) (lf 9372026965513663807564) (lf 8389107765) (lf 8389107765)) (lf 7852564549) (lf 3547567)) (node (node (lf 12148056197) (lf 8855247897879028072492) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 78074452492296) (lf 57729259987013) (lf 57729259987013)) (lf 68726792478765) (lf 3424599)) (node (node (lf 97318390292621) (lf 1135002771931267118) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027648652) (lf 90169885884436) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1085498367919587536) (lf 139648916504592))) (node (node (node (lf 1140924423) (lf 1144026468625399884) (lf 1140924423) (lf 1140924423)) (node (lf 65424633159703) (lf 16912449600) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 15973417070) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775554745)) (node (node (lf 1237015) (lf 900818886352863248) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 138555109113976) (lf 1564855) (lf 1564855)) (lf 7986815079) (lf 3424537)) (node (node (lf 100617059360903) (lf 900814489917128748) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 7969876220142187741192) (lf 57729796874249) (lf 57729796874249)) (lf 139104396091621) (lf 3342691)) (node (node (lf 1433647) (lf 9298059832039456702516) (lf 1433647) (lf 1433647)) (node (lf 131955422757064) (lf 1107982275423682582) (lf 131955422757064) (lf 131955422757064)) (lf 68727329300533) (lf 963865988708352046)))) (node (node (node (node (lf 1597579) (lf 100059853537315) (lf 1597579) (lf 1597579)) (node (lf 8781442908838841073806) (lf 100062001102902) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134154513055892) (lf 1107986674543935526) (lf 134154513055892) (lf 134154513055892)) (lf 69827109511283)) (node (node (lf 9887797121270128132100) (lf 1135024764781297750) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16711622837) (lf 131954818023496) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401457348696) (lf 118761215164496) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14020088513050675347516)) (node (node (lf 221203) (lf 1117002666804314128) (lf 221203) (lf 221203)) (node (lf 11953832472922519257092) (lf 16845488142) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 13282196222757368004680) (lf 3359031)) (node (node (lf 828759099600830600) (lf 810743596881182766) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8560262142083443769480) (lf 828753600296828940) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203907735787) (lf 3375485))) (node (node (node (lf 11074084997) (lf 548928) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 117659958689846) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 1107994371796418630) (lf 135804116066455) (lf 135804116066455)) (lf 140204444672231)) (node (node (lf 44531361898505) (lf 1135039058432458864) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564851) (lf 138552156323916) (lf 1564851) (lf 1564851)) (lf 1925315) (lf 1148555360443678942)) (node (node (lf 1351843) (lf 1144052852273938448) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 16846028880) (lf 127008023060679) (lf 127008023060679)) (lf 16175145161) (lf 3260741)) (node (node (lf 15772016811) (lf 112161863598126) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082829) (lf 936845489046421518) (lf 114912724082829) (lf 114912724082829)) (lf 62129856913489) (lf 10939269136))) (node (node (node (lf 9597689991) (lf 1144024269602144328) (lf 9597689991) (lf 9597689991)) (node (lf 101716973625493) (lf 109957605818432) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 1107994372333289542) (lf 14564384969) (lf 14564384969)) (lf 9150697582724241866934)) (node (node (lf 945853788350218387) (lf 1144008871808172048) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16980091061) (lf 14362083414) (lf 16980091061) (lf 16980091061)) (lf 16443580645) (lf 3326217)) (node (node (lf 125906229502117) (lf 7379517379178834346028) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 828744803935240200) (lf 44535120453641) (lf 44535120453641)) (lf 68727060930605) (lf 3391835)) (node (node (lf 130303739125901) (lf 7527091336166825705524) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 936849887495585812) (lf 62128917192781) (lf 62128917192781)) (lf 1085498367650955440) (lf 94568939257900))) (node (node (node (lf 13490004103) (lf 786499) (lf 13490004103) (lf 13490004103)) (node (lf 11437512784544503480342) (lf 1144031961552699456) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728715) (lf 8560181070686570725444) (lf 1728715) (lf 1728715)) (lf 136905641238713)) (node (node (lf 10256777044238822162438) (lf 1135006070465789968) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2089151) (lf 1117010363385905238) (lf 2089151) (lf 2089151)) (lf 7449927719) (lf 3227941)) (node (node (lf 11208532105) (lf 9298077842039919706156) (lf 11208532105) (lf 11208532105)) (node (lf 110514274869385) (lf 8560181037701221892104) (lf 110514274869385) (lf 110514274869385)) (lf 139104396091565) (lf 3342697)) (node (node (lf 11142112669538808283150) (lf 8855355988668131672116) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1990867) (lf 12349259798) (lf 1990867) (lf 1990867)) (lf 136905641320629) (lf 1135002774548742190))))) (node (node (node (node (node (lf 1106053) (lf 12080021539) (lf 1106053) (lf 1106053)) (node (lf 97318524510375) (lf 136351522422836) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564352149) (lf 972874287541846052) (lf 14564352149) (lf 14564352149)) (lf 16980582645)) (node (node (lf 9597722763) (lf 16644333688) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418967) (lf 1117024657037197376) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389402717) (lf 8560262135479863541828) (lf 8389402717) (lf 8389402717)) (lf 1121531563521802424)) (node (node (lf 14429642887) (lf 1116992771199516688) (lf 14429642887) (lf 14429642887)) (node (lf 21475369022) (lf 1117024657037197408) (lf 21475369022) (lf 21475369022)) (lf 15638257863) (lf 3211559)) (node (node (lf 12416508041) (lf 138550008840236) (lf 12416508041) (lf 12416508041)) (node (lf 119311039013061) (lf 114358336749576) (lf 119311039013061) (lf 119311039013061)) (lf 139104127393965) (lf 3457393))) (node (node (node (lf 1409359877) (lf 100066497658934) (lf 1409359877) (lf 1409359877)) (node (lf 132503030849709) (lf 7896107283534492270646) (lf 132503030849709) (lf 132503030849709)) (node (lf 65426915254295) (lf 127554489745446) (lf 65426915254295) (lf 65426915254295)) (lf 69827109511223)) (node (node (lf 13758734477) (lf 131948912312387) (lf 13758734477) (lf 13758734477)) (node (lf 1007677) (lf 9150548940839411433544) (lf 1007677) (lf 1007677)) (node (lf 106994141370981130044981282) (lf 135254426697816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 139105000128700)) (node (node (lf 12617678988) (lf 1135019264605519888) (lf 12617678988) (lf 12617678988)) (node (lf 125907840344261) (lf 16845668388) (lf 125907840344261) (lf 125907840344261)) (lf 16175145191) (lf 3522875)) (node (node (lf 1044936280432214152) (lf 7896026214343152943150) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1053954476615417994) (lf 882806691430170636) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 140203773485231) (lf 3506557))) (node (node (node (lf 13221798021) (lf 13087014976) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412517) (lf 139650191573046) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061472918) (lf 1062968271127281752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905775308983)) (node (node (lf 1225023080250851336) (lf 1144050653250650179) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 2056363) (lf 9371909871923351961676) (lf 2056363) (lf 2056363)) (lf 1876069) (lf 3187075)) (node (node (lf 10773132750418740527108) (lf 9371729710346070769708) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 963880284776317062) (lf 16846323828) (lf 963880284776317062) (lf 963880284776317062)) (lf 15906726091) (lf 3293511)) (node (node (lf 59926403915789) (lf 136351119769646) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 7969930266636251168782) (lf 114912724033677) (lf 114912724033677)) (lf 132507192107241) (lf 117658683621392))) (node (node (node (lf 11208351879) (lf 112156629106723) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 1117004865827602496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778333) (lf 1071975470918910040) (lf 778333) (lf 778333)) (lf 66528440393817)) (node (node (lf 12147925139) (lf 11677319184) (lf 12147925139) (lf 12147925139)) (node (lf 4362592311) (lf 16107044960) (lf 4362592311) (lf 4362592311)) (lf 15906676901) (lf 3457297)) (node (node (lf 10847144907794593103878) (lf 918828887084367916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 11812274184) (lf 57729796874309) (lf 57729796874309)) (lf 110016382146554406048989228) (lf 3473761)) (node (node (lf 130303739076749) (lf 98962489475124) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843385361) (lf 792723704437309462) (lf 62127843385361) (lf 62127843385361)) (lf 16577880275) (lf 1080958479508570156)))) (node (node (node (node (lf 1597573) (lf 963869287243235380) (lf 1597573) (lf 1597573)) (node (lf 131403519221927) (lf 1135006070466150452) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443449541) (lf 1107986674409717796) (lf 16443449541) (lf 16443449541)) (lf 16712114357)) (node (node (lf 13624270987) (lf 16913031292) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925142) (lf 1144052852273938496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620447) (lf 8560226107782356140102) (lf 8523620447) (lf 8523620447)) (lf 1024123)) (node (node (lf 5972877333) (lf 112155286831120) (lf 5972877333) (lf 5972877333)) (node (lf 614467) (lf 1144052852273938528) (lf 614467) (lf 614467)) (lf 16577781959) (lf 3391789)) (node (node (lf 15637815461) (lf 1135001672419639340) (lf 15637815461) (lf 15637815461)) (node (lf 128106595131529) (lf 127552476479496) (lf 128106595131529) (lf 128106595131529)) (lf 9298240007368015970476) (lf 3252619))) (node (node (node (lf 2483134469) (lf 1135007169977540662) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 9371846809433940754486) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 118759605272664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69826975260727)) (node (node (lf 25839664226311) (lf 138549404860512) (lf 25839664226311) (lf 25839664226311)) (node (lf 1007679) (lf 9298239987019668127816) (lf 1007679) (lf 1007679)) (lf 1876163) (lf 14093884496544902529118)) (node (node (lf 1564815) (lf 16107044880) (lf 1564815) (lf 1564815)) (node (lf 15369609413) (lf 1441819) (lf 15369609413) (lf 15369609413)) (lf 132506789388489) (lf 3440961)) (node (node (lf 7181017131) (lf 918829986595995694) (lf 7181017131) (lf 7181017131)) (node (lf 59929625501773) (lf 1044936278015803404) (lf 59929625501773) (lf 59929625501773)) (lf 1080995317913796782) (lf 3408255))) (node (node (node (lf 4764803079) (lf 138549404860480) (lf 4764803079) (lf 4764803079)) (node (lf 11363716799950764785684) (lf 1116992771199860790) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 66526963769431) (lf 1099008063262589036) (lf 66526963769431) (lf 66526963769431)) (lf 140204310323415)) (node (node (lf 3422724115) (lf 810742494416699408) (lf 3422724115) (lf 3422724115)) (node (lf 4362575917) (lf 1144026463994642508) (lf 4362575917) (lf 4362575917)) (lf 7047258149) (lf 3449251)) (node (node (lf 12148121765) (lf 7527082324569524437036) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 76974940848136) (lf 1646665) (lf 1646665)) (lf 15772246187) (lf 3539277)) (node (node (lf 11068532865973856059404) (lf 9150548926545760272430) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 936861435992506508) (lf 828744804740546580) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507191877809) (lf 136350381572112))) (node (node (node (lf 13356032135) (lf 1117004865827602499) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 786496) (lf 1499191) (lf 1499191)) (node (lf 778315) (lf 15570763880) (lf 778315) (lf 778315)) (lf 1693419988264484952)) (node (node (lf 1220741) (lf 1144009971319816208) (lf 1220741) (lf 1220741)) (node (lf 8523341879) (lf 136355548954736) (lf 8523341879) (lf 8523341879)) (lf 9003074085041038983332) (lf 3178773)) (node (node (lf 15503581351) (lf 1116987273641459756) (lf 15503581351) (lf 15503581351)) (node (lf 57729259970569) (lf 12349145096) (lf 57729259970569) (lf 57729259970569)) (lf 139104127639757) (lf 3162467)) (node (node (lf 8707709976289488486540) (lf 109963242962996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027423944) (lf 936845489583292438) (lf 14027423944) (lf 14027423944)) (lf 68727329415221) (lf 95668450885678)))) (node (node (node (node (lf 1597575) (lf 1135006073083625524) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 918834384642506806) (lf 131403384938639) (lf 131403384938639)) (node (lf 134154915823812) (lf 101166882275366) (lf 134154915823812) (lf 134154915823812)) (lf 16443547829)) (node (node (lf 24740152582155) (lf 117658683703382) (lf 24740152582155) (lf 24740152582155)) (node (lf 12416639157) (lf 9371864833728054919240) (lf 12416639157) (lf 12416639157)) (node (lf 2089183) (lf 127556637229126) (lf 2089183) (lf 2089183)) (lf 2056435)) (node (node (lf 153937533648916) (lf 139646432968720) (lf 153937533648916) (lf 153937533648916)) (node (lf 1663171) (lf 101164465217548) (lf 1663171) (lf 1663171)) (lf 66528037642313) (lf 3457327)) (node (node (lf 15637881009) (lf 9372080991117006307372) (lf 15637881009) (lf 15637881009)) (node (lf 8560262142083443769540) (lf 792714907673067532) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 69826572574767) (lf 3539321))) (node (node (node (lf 4630814725) (lf 112155286831139) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 9150503894947532996662) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 13154779204) (lf 119311441649815) (lf 119311441649815)) (lf 140204444672243)) (node (node (lf 95667109314694) (lf 139646433230915) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548467) (lf 13690994764) (lf 1548467) (lf 1548467)) (lf 1892547) (lf 115457101795695841518534718)) (node (node (lf 319523) (lf 1135039055815114768) (lf 319523) (lf 319523)) (node (lf 12027736550504451858498) (lf 16845930564) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 15638241481) (lf 3547567)) (node (node (lf 11611234443) (lf 1135002771931004974) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 114358605185036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1974385) (lf 94568939094032))) (node (node (node (lf 2617434119) (lf 109962102308936) (lf 2617434119) (lf 2617434119)) (node (lf 99517816152213) (lf 9372080996614564446262) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288969) (lf 16510222454) (lf 6510288969) (lf 6510288969)) (lf 9372063017957968363734)) (node (node (lf 12013723795) (lf 1080958476085461008) (lf 12013723795) (lf 12013723795)) (node (lf 8389107757) (lf 9298276018015710412876) (lf 8389107757) (lf 8389107757)) (lf 7852564517) (lf 3383707)) (node (node (lf 15369412773) (lf 9297969755648862617644) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 828743704423596040) (lf 40136939708425) (lf 40136939708425)) (lf 59930564993069) (lf 3490135)) (node (node (lf 130304007577771) (lf 1144009971320225838) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 101166882127892) (lf 1712209) (lf 1712209)) (lf 1085498367919587504) (lf 139646432993296))) (node (node (node (lf 1140924421) (lf 14362001475) (lf 1140924421) (lf 1140924421)) (node (lf 11437512784544503578662) (lf 17046683712) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827027) (lf 16376070260) (lf 1827027) (lf 1827027)) (lf 136905775456473)) (node (node (lf 5838659603) (lf 918833285130780688) (lf 5838659603) (lf 5838659603)) (node (lf 17114325175) (lf 139654620758136) (lf 17114325175) (lf 17114325175)) (lf 7047274567) (lf 3490073)) (node (node (lf 127005875364007) (lf 112161729380396) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 8560172030501967134728) (lf 57730333745161) (lf 57730333745161)) (lf 132507057823949) (lf 3178857)) (node (node (lf 25841409253391) (lf 9371846808334429126708) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 11812388886) (lf 1728595) (lf 1728595)) (lf 13724918087124272316468) (lf 95668451147822)))) (node (node (node (node (lf 1335443) (lf 100066497396790) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715651726) (lf 1080963973643763766) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134154915709076) (lf 12349390886) (lf 134154915709076) (lf 134154915709076)) (lf 66528440377431)) (node (node (lf 11610988683) (lf 1135024766928781398) (lf 11610988683) (lf 11610988683)) (node (lf 136351858475188) (lf 136352864600136) (lf 136351858475188) (lf 136351858475188)) (node (lf 1585320401457348688) (lf 127557308317776) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088513050675216444)) (node (node (lf 221195) (lf 1135017065582231568) (lf 221195) (lf 221195)) (node (lf 97926681079912863791333380) (lf 16845537300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13282196226605860044872) (lf 3424567)) (node (node (lf 1044936280432230564) (lf 9297969756748374245422) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8560262142083443753096) (lf 936845488912203788) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507192090799) (lf 3391869))) (node (node (node (lf 13221568645) (lf 1597504) (lf 13221568645) (lf 13221568645)) (node (lf 16308953267) (lf 12214599734) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571270) (lf 13288996934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204444672215)) (node (node (lf 44531361882121) (lf 1144046257687216240) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564843) (lf 139651667968076) (lf 1564843) (lf 1564843)) (lf 1925283) (lf 1148555360443547838)) (node (node (lf 1368227) (lf 6641611587432091074604) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 16846094424) (lf 118210990497927) (lf 118210990497927)) (lf 16712016073) (lf 3293509)) (node (node (lf 8633859947400709554314) (lf 918829987938271278) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 11812323342) (lf 130305886871749) (lf 130305886871749)) (lf 62129722695761) (lf 112161125400592))) (node (node (node (lf 10134560903) (lf 13691543628) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025301) (lf 1135017065582231616) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711885015) (lf 13289062470) (lf 16711885015) (lf 16711885015)) (lf 9372063017957162926262)) (node (node (lf 1220629) (lf 810743593928343568) (lf 1220629) (lf 1220629)) (node (lf 1548461) (lf 131955757547606) (lf 1548461) (lf 1548461)) (lf 15638241477) (lf 3522827)) (node (node (lf 125906229436549) (lf 100067101294636) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745223) (lf 90169080578056) (lf 57730333745223) (lf 57730333745223)) (lf 62129722466349) (lf 3318163)) (node (node (lf 130304007577765) (lf 100067638165556) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395921) (lf 12349243412) (lf 53331750395921) (lf 53331750395921)) (lf 1085497268139327664) (lf 11544059948))) (node (node (node (lf 13490004101) (lf 1597536) (lf 13490004101) (lf 13490004101)) (node (lf 135802102669491) (lf 131948912312384) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056403) (lf 108864805060676) (lf 2056403) (lf 2056403)) (lf 136905641107641)) (node (node (lf 12282159251) (lf 1144013269854748688) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028284) (lf 1135024762163822678) (lf 175926223028284) (lf 175926223028284)) (lf 7986798663) (lf 3260709)) (node (node (lf 15637733541) (lf 117659287601196) (lf 15637733541) (lf 15637733541)) (node (lf 119311039013063) (lf 108860778528776) (lf 119311039013063) (lf 119311039013063)) (lf 132507057627309) (lf 3244397)) (node (node (lf 11142328850567594852390) (lf 9150503893848021368884) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728659) (lf 114359276273686) (lf 1728659) (lf 1728659)) (lf 16980549875) (lf 1144009973803499566))))) (node (node (node (node (node (lf 1138821) (lf 12080930868) (lf 1138821) (lf 1138821)) (node (lf 97318524510351) (lf 138550545711156) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443400389) (lf 1062946280089419812) (lf 16443400389) (lf 16443400389)) (lf 139104933028021)) (node (node (lf 11476770955) (lf 16643981379) (lf 11476770955) (lf 11476770955)) (node (lf 135801968320663) (lf 1135039055815114816) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369933) (lf 118760409858116) (lf 8389369933) (lf 8389369933)) (lf 9187586568371679461560)) (node (node (lf 14429905047) (lf 1135007169977434128) (lf 14429905047) (lf 14429905047)) (node (lf 21475369020) (lf 1135039055815114848) (lf 21475369020) (lf 21475369020)) (lf 16577847527) (lf 3260711)) (node (node (lf 15637733513) (lf 139649520484396) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035269) (lf 8560262102494514708488) (lf 128107132035269) (lf 128107132035269)) (lf 9298240007368016167116) (lf 3482023))) (node (node (node (lf 2483101701) (lf 107214598307894) (lf 2483101701) (lf 2483101701)) (node (lf 16174686383) (lf 900819987475267638) (lf 16174686383) (lf 16174686383)) (node (lf 65426780905495) (lf 107764488994884) (lf 65426780905495) (lf 65426780905495)) (lf 66528440279095)) (node (node (lf 918828891447050372) (lf 131954482479200) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516147) (lf 1080973869248675912) (lf 516147) (lf 516147)) (lf 1892581) (lf 139105000063164)) (node (node (lf 1237135) (lf 1144026463994478608) (lf 1237135) (lf 1237135)) (node (lf 112713432342661) (lf 16845684774) (lf 112713432342661) (lf 112713432342661)) (lf 16712016103) (lf 3350935)) (node (node (lf 1400875) (lf 819750796135940142) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 891813890684928012) (lf 1679437) (lf 1679437)) (lf 140203773452463) (lf 3539325))) (node (node (node (lf 1105927) (lf 131952334995520) (lf 1105927) (lf 1105927)) (node (lf 64324987297813) (lf 963870382258569270) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 1108004267401068632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204310421719)) (node (node (lf 1225023080250834952) (lf 1144052854756982908) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1126004373065187498) (lf 1080976068271931468) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 7315726437) (lf 3326211)) (node (node (lf 10773348927599370608674) (lf 6715425585324827770924) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1035937878814244998) (lf 16846340214) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906726059) (lf 3342663)) (node (node (lf 11068316684945203691532) (lf 138550143057966) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306155323533) (lf 114358739402766) (lf 130306155323533) (lf 130306155323533)) (lf 132507192107217) (lf 10939531280))) (node (node (node (lf 13355835527) (lf 112161125564492) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 1135019264605519936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761939) (lf 1108004267937939544) (lf 761939) (lf 761939)) (lf 66528440295513)) (node (node (lf 1220755) (lf 1080959575597105168) (lf 1220755) (lf 1220755)) (node (lf 4362592303) (lf 16643981408) (lf 4362592303) (lf 4362592303)) (lf 16443547845) (lf 3490065)) (node (node (lf 10847144912192639614982) (lf 11543248940) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 936849886690279432) (lf 44535120437257) (lf 44535120437257)) (lf 139104396091627) (lf 3490145)) (node (node (lf 6936768500368374268044) (lf 1116991671687970868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192721) (lf 7969732112650693017622) (lf 62128917192721) (lf 62128917192721)) (lf 16577880243) (lf 1135001675037114412)))) (node (node (node (node (lf 1138823) (lf 98966986031156) (lf 1138823) (lf 1138823)) (node (lf 131403519221903) (lf 9150666023434607001652) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564237461) (lf 12349374500) (lf 14564237461) (lf 14564237461)) (lf 16980549861)) (node (node (lf 13624500363) (lf 17046986878) (lf 13624500363) (lf 13624500363)) (node (lf 9076626847213796245654) (lf 112163608428616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604055) (lf 114362497499206) (lf 8523604055) (lf 8523604055)) (lf 1040507)) (node (node (lf 5972877321) (lf 524304) (lf 5972877321) (lf 5972877321)) (node (lf 680003) (lf 9372081032898448162936) (lf 680003) (lf 680003)) (lf 16577781927) (lf 3457325)) (node (node (lf 12416491657) (lf 1144008871808598060) (lf 12416491657) (lf 12416491657)) (node (lf 119311039013001) (lf 129751499767816) (lf 119311039013001) (lf 119311039013001)) (lf 9298226494919463764140) (lf 3424633))) (node (node (node (lf 4630618117) (lf 1144014371850010678) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 112162400469046) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 127555698294888) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 69826975162455)) (node (node (lf 1215997189164187654) (lf 138546787385411) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 417835) (lf 9372062992111659581512) (lf 417835) (lf 417835)) (lf 1876131) (lf 14093884496544902529086)) (node (node (lf 1826959) (lf 16643981328) (lf 1826959) (lf 1826959)) (node (lf 13758931077) (lf 2056368) (lf 13758931077) (lf 13758931077)) (lf 16175145189) (lf 3473729)) (node (node (lf 3154468875) (lf 11677466670) (lf 3154468875) (lf 3154468875)) (node (lf 59928820162573) (lf 1071957875780075532) (lf 59928820162573) (lf 59928820162573)) (lf 1144046262788374702) (lf 3441023))) (node (node (node (lf 1543626759) (lf 139648916504640) (lf 1543626759) (lf 1543626759)) (node (lf 11363716799950764670996) (lf 1135007169977778230) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 6510288983) (lf 15839133804) (lf 6510288983) (lf 6510288983)) (lf 140204310323383)) (node (node (lf 82814444134824463330082835) (lf 819749693805658128) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8389140541) (lf 9150666036628746534988) (lf 8389140541) (lf 8389140541)) (lf 7852630117) (lf 3482023)) (node (node (lf 11611185285) (lf 98967589650476) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 792711608869699592) (lf 44535120453701) (lf 44535120453701)) (lf 9224444023324234301610) (lf 3244369)) (node (node (lf 11068532865973856010252) (lf 9371909855430677545006) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1062963875027697804) (lf 7969669061156398088212) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 132507057856689) (lf 136347495456784))) (node (node (node (lf 7305658333200028598407) (lf 1144026466477916236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 30239992635415) (lf 16107044928) (lf 30239992635415) (lf 30239992635415)) (node (lf 778267) (lf 15839199340) (lf 778267) (lf 778267)) (lf 1693419988130267224)) (node (node (lf 1482901) (lf 819754091852234768) (lf 1482901) (lf 1482901)) (node (lf 8523341871) (lf 138554572243056) (lf 8523341871) (lf 8523341871)) (lf 1892455) (lf 3277077)) (node (node (lf 12282290311) (lf 1135001672419377196) (lf 12282290311) (lf 12282290311)) (node (lf 57730333810761) (lf 7305793433487435923464) (lf 57730333810761) (lf 57730333810761)) (lf 139104127639725) (lf 3195235)) (node (node (lf 8707709974640019669132) (lf 900818887963639860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16107839692) (lf 972874286602321942) (lf 16107839692) (lf 16107839692)) (lf 68727597867109) (lf 918829992434565166)))) (node (node (node (node (lf 1204363) (lf 1135014320561684532) (lf 1204363) (lf 1204363)) (node (lf 7010555477762724118670) (lf 12214337590) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 118761350267028) (lf 11812519974) (lf 118761350267028) (lf 118761350267028)) (lf 9298276040563618513076)) (node (node (lf 24740152582149) (lf 1080981569252753494) (lf 24740152582149) (lf 24740152582149)) (node (lf 136901614297269) (lf 117661166649416) (lf 136901614297269) (lf 136901614297269)) (node (lf 12986944728738600517712) (lf 8560262142076933308496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2056427)) (node (node (lf 153937533648904) (lf 918844280247222288) (lf 153937533648904) (lf 153937533648904)) (node (lf 1728707) (lf 101164466003980) (lf 1728707) (lf 1728707)) (lf 13282196226605860044900) (lf 3391797)) (node (node (lf 15637815433) (lf 810743594733699118) (lf 15637815433) (lf 15637815433)) (node (lf 8560226109437932765320) (lf 828744804203675660) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 69826438324271) (lf 3187075))) (node (node (node (lf 9463472261) (lf 524323) (lf 9463472261) (lf 9463472261)) (node (lf 12148170899) (lf 9298077847537477845046) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 936857585956028486) (lf 135804250415255) (lf 135804250415255)) (lf 136905775538391)) (node (node (lf 9346855575561) (lf 1117024659922944112) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548459) (lf 131955086458956) (lf 1548459) (lf 1548459)) (lf 1892515) (lf 140204310388959)) (node (node (lf 352291) (lf 1135043453861691408) (lf 352291) (lf 352291)) (node (lf 12027736542807803314182) (lf 16845946950) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 136905372803273) (lf 3178821)) (node (node (lf 15772000427) (lf 1144009971319963694) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 91268994875406) (lf 114912724082885) (lf 114912724082885)) (lf 62129856946281) (lf 98966985670672))) (node (node (node (lf 4764917767) (lf 109964249792584) (lf 4764917767) (lf 4764917767)) (node (lf 134702322573461) (lf 918844280247222336) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120967257) (lf 13154844740) (lf 8120967257) (lf 8120967257)) (lf 9372063017957968363702)) (node (node (lf 14161207443) (lf 1116987273641295888) (lf 14161207443) (lf 14161207443)) (node (lf 12685058221) (lf 9372062994310682837068) (lf 12685058221) (lf 12685058221)) (lf 6778560549) (lf 3178761)) (node (node (lf 15369281669) (lf 9371756731943835041836) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852103) (lf 7674512142180183867400) (lf 48933703852103) (lf 48933703852103)) (lf 62129722662989) (lf 3539287)) (node (node (lf 95119232770189) (lf 9372026949020989390894) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 1062946279015677972) (lf 53331750395977) (lf 53331750395977)) (lf 8892402629997261095088) (lf 783720904101576748))) (node (node (node (lf 4899086345) (lf 786467) (lf 4899086345) (lf 4899086345)) (node (lf 11437512784544503578646) (lf 117654187327552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827019) (lf 16510287990) (lf 1827019) (lf 1827019)) (lf 136905775456441)) (node (node (lf 3691175943) (lf 12080021520) (lf 3691175943) (lf 3691175943)) (node (lf 1564847) (lf 139654889193596) (lf 1564847) (lf 1564847)) (lf 7047274535) (lf 3178789)) (node (node (lf 127005875298439) (lf 918828888426643500) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614661) (lf 107761266884616) (lf 114912455614661) (lf 114912455614661)) (lf 132507057823917) (lf 3211625)) (node (node (lf 61026049810471) (lf 112162266251316) (lf 61026049810471) (lf 61026049810471)) (node (lf 5839151123) (lf 936849887629803542) (lf 5839151123) (lf 5839151123)) (lf 139104933028083) (lf 1080959579020197934)))) (node (node (node (node (lf 1597587) (lf 918834390481076278) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715618958) (lf 1116992771199598646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 107763280150566) (lf 1761367) (lf 1761367)) (lf 66528440377399)) (node (node (lf 13758472331) (lf 1144031966183538774) (lf 13758472331) (lf 13758472331)) (node (lf 516157) (lf 138551887888456) (lf 516157) (lf 516157)) (node (lf 1585320401457315920) (lf 129756331606096) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14020088513050138345532)) (node (node (lf 1220749) (lf 1144024264971190288) (lf 1220749) (lf 1220749)) (node (lf 11953940559313576148996) (lf 16845553686) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13282196226605860028488) (lf 3506487)) (node (node (lf 1044931881714614408) (lf 819750793988456494) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663051) (lf 972874285931233292) (lf 1663051) (lf 1663051)) (lf 140203907735783) (lf 3416479))) (node (node (node (lf 11074117765) (lf 117658683621440) (lf 11074117765) (lf 11074117765)) (node (lf 16308920467) (lf 131953610063926) (lf 16308920467) (lf 16308920467)) (node (lf 8191327264458147414166) (lf 972891880533196880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204444672183)) (node (node (lf 1224988445433233416) (lf 1144046255204073539) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2056383) (lf 963882476886474828) (lf 2056383) (lf 2056383)) (lf 1990851) (lf 1148555359906676926)) (node (node (lf 1400995) (lf 6715398563727063498796) (lf 1400995) (lf 1400995)) (node (lf 127007083520135) (lf 16846225512) (lf 127007083520135) (lf 127007083520135)) (lf 9150666052579048063176) (lf 3342661)) (node (node (lf 1417261) (lf 117659421818926) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 936849887092932622) (lf 112713566560397) (lf 112713566560397)) (lf 1657386792662171728) (lf 1335312))) (node (node (node (lf 11208302727) (lf 13690830915) (lf 11208302727) (lf 11208302727)) (node (lf 103915996881045) (lf 13690830912) (lf 103915996881045) (lf 103915996881045)) (node (lf 136903762043081) (lf 1062963873617641552) (lf 136903762043081) (lf 136903762043081)) (lf 9372058511608756486326)) (node (node (lf 3556941843) (lf 819750793317302288) (lf 3556941843) (lf 3556941843)) (node (lf 16980091053) (lf 136353804124246) (lf 16980091053) (lf 16980091053)) (lf 15638241445) (lf 3244301)) (node (node (lf 8412526040113556504708) (lf 819749696624312364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 91268592222216) (lf 48933166964745) (lf 48933166964745)) (lf 68726792429613) (lf 3375457)) (node (node (lf 103915728511117) (lf 9297978767246163886132) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418129) (lf 107762072190996) (lf 62127843418129) (lf 62127843418129)) (lf 7986913395) (lf 963864889196724268))) (node (node (node (lf 109960357789828) (lf 16107462768) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802505339063) (lf 136347495694400) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056395) (lf 7969930296323065118788) (lf 2056395) (lf 2056395)) (lf 136904835801273)) (node (node (lf 14429642899) (lf 100059853537296) (lf 14429642899) (lf 14429642899)) (node (lf 175926223028284) (lf 1144031961552781398) (lf 175926223028284) (lf 175926223028284)) (lf 7986798631) (lf 3309861)) (node (node (lf 12416589991) (lf 11543511084) (lf 12416589991) (lf 12416589991)) (node (lf 114912455614601) (lf 7969930263337716285448) (lf 114912455614601) (lf 114912455614601)) (lf 139104127590605) (lf 3285391)) (node (node (lf 11142328842320922066958) (lf 9298077846437966217268) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16309215443) (lf 9002983967960930648086) (lf 16309215443) (lf 16309215443)) (lf 139104664576181) (lf 819754099167117364))))) (node (node (node (node (node (lf 1204357) (lf 12080144436) (lf 1204357) (lf 1204357)) (node (lf 131403519221931) (lf 139650057355316) (lf 131403519221931) (lf 131403519221931)) (node (lf 14161584277) (lf 1098975077108449316) (lf 14161584277) (lf 14161584277)) (lf 16712114405)) (node (node (lf 13624254603) (lf 16912769148) (lf 13624254603) (lf 13624254603)) (node (lf 7010591510958326464662) (lf 1135043453861691456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 127556503011396) (lf 1826911) (lf 1826911)) (lf 1121531562716496056)) (node (node (lf 963870385950048390) (lf 1144014369366392848) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 565315) (lf 1144046255204073568) (lf 565315) (lf 565315)) (lf 16040911047) (lf 3309863)) (node (node (lf 12416589989) (lf 1080958476085887020) (lf 12416589989) (lf 12416589989)) (node (lf 114912455598217) (lf 8707836055084459556872) (lf 114912455598217) (lf 114912455598217)) (lf 9298240007368016167084) (lf 3178869))) (node (node (node (lf 4630585349) (lf 1080963977066709046) (lf 4630585349) (lf 4630585349)) (node (lf 16174686381) (lf 8855337975369133785142) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215151174) (lf 108864000622662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 66528440148023)) (node (node (lf 1171471) (lf 136350381572192) (lf 1171471) (lf 1171471)) (node (lf 516139) (lf 1117002666804510792) (lf 516139) (lf 516139)) (lf 1925349) (lf 1139548161054703804)) (node (node (lf 1564823) (lf 14362001424) (lf 1564823) (lf 1564823)) (node (lf 15369576645) (lf 12349472795) (lf 15369576645) (lf 15369576645)) (lf 15638257865) (lf 3375425)) (node (node (lf 3154485291) (lf 9150404811357684154414) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 936849886958714892) (lf 59928820162629) (lf 59928820162629)) (lf 1144046262788374758) (lf 3359103))) (node (node (node (lf 1006706695) (lf 136350381572160) (lf 1006706695) (lf 1006706695)) (node (lf 11363464594523139899412) (lf 9150548930943806783542) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1777753) (lf 14496956504) (lf 1777753) (lf 1777753)) (lf 140204310421687)) (node (node (lf 1204243) (lf 1144052856904466556) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 1117004865827766348) (lf 1548349) (lf 1548349)) (lf 7852597349) (lf 3350935)) (node (node (lf 10773348923200854310916) (lf 810742495222071340) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466154191170060422) (lf 792710509358055432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040943819) (lf 3391821)) (node (node (lf 11068532865973856059428) (lf 139649654702126) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130305886822541) (lf 118756785979406) (lf 130305886822541) (lf 130305886822541)) (lf 132507192107185) (lf 6442999824))) (node (node (node (lf 11208417415) (lf 112163273048140) (lf 11208417415) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 1144026463994478656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1007709) (lf 14497022040) (lf 1007709) (lf 1007709)) (lf 66528306077785)) (node (node (lf 12147925139) (lf 1116988373152940048) (lf 12147925139) (lf 12147925139)) (node (lf 8523358271) (lf 16912449632) (lf 8523358271) (lf 8523358271)) (lf 16443547813) (lf 3522833)) (node (node (lf 12282355879) (lf 94564442964012) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745221) (lf 972878683709308936) (lf 57730333745221) (lf 57730333745221)) (lf 132507057873101) (lf 3514795)) (node (node (lf 8707709976289488486564) (lf 1135006070465888308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226405969936) (lf 101166882144278) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 9224480056519836713138) (lf 1144008874291871788)))) (node (node (node (node (lf 1204359) (lf 98962489499700) (lf 1204359) (lf 1204359)) (node (lf 131403384971431) (lf 9298239976024551850036) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443449493) (lf 114360215797796) (lf 16443449493) (lf 16443449493)) (lf 139104664461493)) (node (node (lf 909820592747806859) (lf 17046683715) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9076653869361651826838) (lf 918844281589432392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587351) (lf 8707836089169320017990) (lf 17114587351) (lf 17114587351)) (lf 2072827)) (node (node (lf 5972860937) (lf 136347495432208) (lf 5972860937) (lf 5972860937)) (node (lf 1614019) (lf 9127026696) (lf 1614019) (lf 1614019)) (lf 15503777959) (lf 3522861)) (node (node (lf 15637880997) (lf 9298276000423524368428) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035209) (lf 792711609138135052) (lf 128107132035209) (lf 128107132035209)) (lf 9298240007367613317292) (lf 3449251))) (node (node (node (lf 2483200005) (lf 1144021519950659638) (lf 2483200005) (lf 2483200005)) (node (lf 3557187603) (lf 918834385984782390) (lf 3557187603) (lf 3557187603)) (node (lf 135804250415315) (lf 135252279689334) (lf 135804250415315) (lf 135804250415315)) (lf 69826975162423)) (node (node (lf 11745222795) (lf 138551552344160) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558540946620442) (lf 9372081006510169096264) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1925351) (lf 14093884496544902398014)) (node (node (lf 122058542596238) (lf 16912449552) (lf 122058542596238) (lf 122058542596238)) (node (lf 8412634141899923931268) (lf 1507355) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136904835899593) (lf 3506497)) (node (node (lf 7181033515) (lf 95663954591790) (lf 7181033515) (lf 7181033515)) (node (lf 59928551661581) (lf 12349177868) (lf 59928551661581) (lf 59928551661581)) (lf 1144046262788341934) (lf 3506559))) (node (node (node (lf 2617368583) (lf 13422362691) (lf 2617368583) (lf 2617368583)) (node (lf 101716973740197) (lf 1144014369366736950) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401673) (lf 15973351534) (lf 5973401673) (lf 5973401673)) (lf 140204310192311)) (node (node (lf 10134659219) (lf 94562295316496) (lf 10134659219) (lf 10134659219)) (node (lf 4094074925) (lf 9298239989218691383372) (lf 4094074925) (lf 4094074925)) (lf 7315693605) (lf 3514795)) (node (node (lf 15369347237) (lf 810742497369554988) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 828740405888663560) (lf 48933166964805) (lf 48933166964805)) (lf 1941613) (lf 3359063)) (node (node (lf 97318390292645) (lf 1080959575597514798) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 792723704303091732) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132507057660081) (lf 138549404860432))) (node (node (node (lf 1122313) (lf 1144026463994478659) (lf 1122313) (lf 1122313)) (node (lf 65424633258023) (lf 16643981376) (lf 65424633258023) (lf 65424633258023)) (node (lf 680011) (lf 1108016362565845102) (lf 680011) (lf 680011)) (lf 136905775554793)) (node (node (lf 12147925125) (lf 98960341893136) (lf 12147925125) (lf 12147925125)) (node (lf 12819292335) (lf 139654083887216) (lf 12819292335) (lf 12819292335)) (lf 7449944167) (lf 3277079)) (node (node (lf 15503646887) (lf 1144008871808335916) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852041) (lf 7674728314962298044424) (lf 48933703852041) (lf 48933703852041)) (lf 130307900154029) (lf 3228003)) (node (node (lf 8707709976289488437388) (lf 8855337974269622157364) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16107839688) (lf 1098975076168925206) (lf 16107839688) (lf 16107839688)) (lf 68727597867061) (lf 11678277678)))) (node (node (node (node (lf 1335435) (lf 1144013272338382900) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 963870381587300406) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134154915823764) (lf 972878685722574886) (lf 134154915823764) (lf 134154915823764)) (lf 2023543)) (node (node (lf 42334217707533) (lf 1117010368419266646) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622839) (lf 13422559304) (lf 16711622839) (lf 16711622839)) (node (lf 12986944728738600517712) (lf 9076770976141740277840) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2072701)) (node (node (lf 153937533632520) (lf 13422362640) (lf 153937533632520) (lf 153937533632520)) (node (lf 11953940561512800755778) (lf 16845471756) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 13282160193960349040712) (lf 3424565)) (node (node (lf 15637880969) (lf 98967723868206) (lf 15637880969) (lf 15637880969)) (node (lf 8560262138234951729288) (lf 792723703766220812) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 69826438291503) (lf 3219847))) (node (node (node (lf 10000343173) (lf 1335360) (lf 10000343173) (lf 10000343173)) (node (lf 16308936883) (lf 9371864823832450269238) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164759) (lf 972886382975057990) (lf 135804116164759) (lf 135804116164759)) (lf 136905775538359)) (node (node (lf 44531361898509) (lf 1117024657037197379) (lf 44531361898509) (lf 44531361898509)) (node (lf 2056381) (lf 136353133035596) (lf 2056381) (lf 2056381)) (lf 1990891) (lf 140204310388927)) (node (node (lf 417827) (lf 1144050653250650128) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 13959299099) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16712081641) (lf 3195205)) (node (node (lf 11745452171) (lf 109962840309806) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323595) (lf 101166882078734) (lf 130306155323595) (lf 130306155323595)) (lf 62129856946257) (lf 100066497314832))) (node (node (node (lf 4765048839) (lf 1117002669690388552) (lf 4765048839) (lf 4765048839)) (node (lf 134702859493557) (lf 13422362688) (lf 134702859493557) (lf 134702859493557)) (node (lf 8120901705) (lf 972886383511928902) (lf 8120901705) (lf 8120901705)) (lf 9372063017957968232630)) (node (node (lf 14161436819) (lf 1135001672419213328) (lf 14161436819) (lf 14161436819)) (node (lf 1548469) (lf 9372081008709192351820) (lf 1548469) (lf 1548469)) (lf 15906709733) (lf 3211529)) (node (node (lf 99517413499013) (lf 819749694476828716) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 81372987424776) (lf 57729796874311) (lf 57729796874311)) (lf 68727060930637) (lf 3359067)) (node (node (lf 130303739125925) (lf 9298276001523035996206) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388905489) (lf 11812372500) (lf 44535388905489) (lf 44535388905489)) (lf 1085498367919390896) (lf 819749701120606252))) (node (node (node (lf 9740205138888510980100) (lf 1335392) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11437512780695877238806) (lf 1117010363385823296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056415) (lf 7674737355146901635140) (lf 2056415) (lf 2056415)) (lf 136905775325369)) (node (node (lf 5838921751) (lf 1080962874132037648) (lf 5838921751) (lf 5838921751)) (node (lf 17114325167) (lf 1080981565830070358) (lf 17114325167) (lf 17114325167)) (lf 7449927751) (lf 3195173)) (node (node (lf 8486322024707295297670) (lf 9150503889449974857772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 7674737322161552801800) (lf 128106595147973) (lf 128106595147973)) (lf 139104396091597) (lf 3309929)) (node (node (lf 61026049777679) (lf 918833286473154612) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761491) (lf 972878684648833046) (lf 1761491) (lf 1761491)) (lf 16712114419) (lf 1116988376039227438)))) (node (node (node (node (lf 7158066364012550996100) (lf 12214362166) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 1135007169977516086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254343) (lf 114360350015526) (lf 65426915254343) (lf 65426915254343)) (lf 69827109511271)) (node (node (lf 11610988677) (lf 131948912312355) (lf 11610988677) (lf 11610988677)) (node (lf 499755) (lf 139651399532616) (lf 499755) (lf 499755)) (node (lf 1585320401323098192) (lf 130855843250256) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 139104664527037)) (node (node (lf 1548437) (lf 13690830864) (lf 1548437) (lf 1548437)) (node (lf 11953940561512599404548) (lf 96768029392923) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 136905372803303) (lf 3359035)) (node (node (lf 1044936279761125512) (lf 7379517380278345973806) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772262603) (lf 1098975075497836556) (lf 15772262603) (lf 15772262603)) (lf 132507192058031) (lf 3441021))) (node (node (node (lf 13221601413) (lf 10939531328) (lf 13221601413) (lf 13221601413)) (node (lf 8929043885775664726162) (lf 136351656640566) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571222) (lf 1062963873080770640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905775440087)) (node (node (lf 10035389073414974177288) (lf 1135043456478969976) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1466539) (lf 9150548943038434689100) (lf 1466539) (lf 1466539)) (lf 1990819) (lf 9408965512754617893054)) (node (node (lf 1466531) (lf 95669054717996) (lf 1466531) (lf 1466531)) (node (lf 127008023044231) (lf 16846258284) (lf 127008023044231) (lf 127008023044231)) (lf 7449976939) (lf 3162439)) (node (node (lf 59926403964965) (lf 11677728814) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871693) (lf 972878684111962126) (lf 130305886871693) (lf 130305886871693)) (lf 1657386792662138960) (lf 548880))) (node (node (node (lf 13355786375) (lf 13691805772) (lf 13355786375) (lf 13355786375)) (node (lf 6936804533563976614036) (lf 112156629106752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711885001) (lf 1107999869891428432) (lf 16711885001) (lf 16711885001)) (lf 2039929)) (node (node (lf 3556941829) (lf 95661806960656) (lf 3556941829) (lf 3556941829)) (node (lf 2072765) (lf 138552827412566) (lf 2072765) (lf 2072765)) (lf 16443613413) (lf 3293453)) (node (node (lf 1368103) (lf 9150404810258172526636) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 101166882029576) (lf 57729259986953) (lf 57729259986953)) (lf 59930162339885) (lf 3408225)) (node (node (lf 130304007577741) (lf 918833285130879028) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192777) (lf 114359142055956) (lf 62128917192777) (lf 62128917192777)) (lf 16577896691) (lf 94568939520044))) (node (node (node (lf 2885787659) (lf 16107044931) (lf 2885787659) (lf 2885787659)) (node (lf 135802102669479) (lf 138546787385408) (lf 135802102669479) (lf 135802102669479)) (node (lf 137453853360330) (lf 8560226106682844512324) (lf 137453853360330) (lf 137453853360330)) (lf 1121531563521933528)) (node (node (lf 118209782145171) (lf 918834384642424848) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223028284) (lf 9150666042126304673878) (lf 175926223028284) (lf 175926223028284)) (lf 6912794663) (lf 3326245)) (node (node (lf 11879637129) (lf 131952938975276) (lf 11879637129) (lf 11879637129)) (node (lf 128107668906183) (lf 8560226073697495678984) (lf 128107668906183) (lf 128107668906183)) (lf 139104127590573) (lf 3375473)) (node (node (lf 11142328850567594852366) (lf 12080382004) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430134419) (lf 118757322850326) (lf 14430134419) (lf 14430134419)) (lf 16443662517) (lf 98966985769012))))))
set_option maxRecDepth 524288 in
private def p23857 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4435e43a386260e8a0aec13902b9153634a854c8d471a3c35146a18d1e1a821a3c311068d08fe09f823e8d4f1a3c353432f861e0cba21cc50b0871350e1798d429a931a446a44cf380d633ca688c30f1a21374e27a81ee9b3b0f0c1974333857e0aec144431d89e60c246ce833283df0d9c18e416589ea04cc6e9816483d307a415a81ee9baf0de46844dab80be342268cc5071a111cfe2788dd3051d1c0627987011a3236321e3c4e1078d1c2639287088e0304cc18487010e7e05946d583369bab00140594d659aca145a692c48f1a490c760188d4d19ca0c726e9cd650a3137466cd8516863b0c1c264831c9b930c246e44dcf860e0c726e6c13302c9369e0998db503ee369a6e5c0b500ed05de033813b050a05da333c4c70cce36326e4c421066d371e2a1847e9b8b07641624cf580d633d26e1c4910889370638484a30e4a1dc21bfc06906fd100e201847e88730c440348439068d34a62458d289b7f0d2c03e4dbd807601f238fc7a90e3e0aba6ddc207058936e616b82c49b6f177c3294db589ee0cd26d9c4b70b5536c601b807c9b5f190c14643c7861e00fc1e34d918a7e158a1bfc50306220dfc6c847078e0e1d0a1e3c3c7065d353e1de847e8f2f18cc260476d8f2e1db4251469f8b0a162434f8d4e9b5b15042d54dab883a09ac083473783720b1236bc6d70e6d134601384d09b5304cc27f81649b4f1d0c38381629b4b0c2427d841f066d07760ee81d10589368e67587408e0f1d6c3834da188ea0f226cfc4c50a31367628c8d9b9ab21dca268c30709a20c72221c6550b461302220c44108e6110a681c06b1a0536661fb843e9b2f177c27284c0851f09c43be428d851a0ae41474d95806a196a3bec1330ef9364e35d85b09b2310cc1a3477d89ea014c0b246ef8bbe19c432c434186220d021a2c77d0ddd09a6032834481df0544077826584d20acc13249478b1e279c16989468b1f0b3416482cb12a5162e2c784a70b15363e3458485012e34f42b081cb0f421c363c2870c8e1f1ccc3874d8d89e614626c5c1a703fd13a6274815c880f101c23f4d898bbe18526c3c5df1b0b139430a4d8381f6034c133829a84fb09f413d82c49b030bbc1434d7f87ca0f745594147826200ac0e181468dff146409881c300561bfa6bec0ed04c5196e04180a48caf195c258865a9af704ec0bbc50d02ed35e605981b3010607b26bbc55719391c8e15787330e4535d6248843a9ae709d43c7c7ad0e371e3c38d4d718caa194c142843c8bcf0fe42f34d6f827a06cc00f4d638096358a6b6c011098135ae27f833586120cd26b4c30900ae0cda6b3c13b0a12130237bc0770dee1b5e3cb86d69acb16bc3b94d6386120cd403b873f0f2a1b52658c68b1961358615787270f521c7a3cdc2e505f91b263cd86c90ebe12623c6c79f0cd21b2e365878c9abf0b3434c431b860e0c6a6aec3090665356e37a8d598f2a1cfa6abc131028d1a6634586989aab016c03e4d538336068c0b4807c9aa31a2c16886989a9f074c1624d4d89920d9c28c4d4b8c221a8a6a4c49305f21af26a3cd370931351619083ca9a871a44247864f0d7535061728d1a9a7f18342fd84c08d571a3431086aa9a7b0b4c2b0869c9a770b3424184891a73126c69bc3011a6b1d943b3872e9a671a3c30186a69a6312142ab8cb08d4b1a3c35186a50bbe137c2604d2f8a8e0e8a696c015010e041c21b847e869301a41a44d2b8d2218cc35d84730bcd34a624d86b11a4f32ac3ae46f18f1e1bc21a4c3110872142c1a44d2585ee1afa691c4cb028d34862d5854103d91016202847e9a3f08ec1624d1d84660a2268dc2cd060134663ca87729a2f033c08346bf8d221afa1a1c311068534561fb847e9a27343c3ba4d1189d2010c197473b8eb61cea687c7970ded0d0e219837b06851de62818d088dff1de40a386c78d8e1bfa104c20904060b12686c47f056e048a685c3110685342618883449a070c446814d0789c61622682c69102ee142428686be9a07143c1a24d01827605da67fc1b10442086a67ec0eb01ca007a67dc4b70c2933e6188834899ef33a424d4cf58622143c1a44cf38276143c0bb4cf187ee106236ec78b0db91bb63be86ec8ef71e2c3bd4cef85b233b634786a499d71e5c39b474f8f521d3a385c79d0e1533a6656875e8ea71d9c3a947518d961d42673c73b0eb61bf2672c7370f2e1dd2671c5ef05a21a6a670c5410b0d1dfe3bf85bc8e2f1c5c3c7879e99bf06c410b4cdd836216040a781e699b712c425b85a699b3129425385a68f4f141432a477f8f4e1ea43bf47838b7a1b36366878299af04f409f82c499ab06c40f54cd3874211fa668c68f05ba160c35346d38da61c6413a4ccf85c632d2666ccbb05f91b9639780c10d9f1b3c3724ccb82960b540f24cc98496331e39487158f3a1c52662c313062a11fa661c24f198132be65785c0998306c416a82c4997f036c0894cbd8d1617bc17e8699197732b43944cb98da61d3c2154cb785aa052c0f64cb5845a09d23b5c6f50b5f1e5438045ad8b5a12bc2d7473185fa1b4636887308d871b0c3b584a28e271e1438947118f521c42659c3f7082d32c62de869d195f1e04656c79d0f3532ae3d487a69953128c3b987950ed5329e18083058f4e1ea43934303860a0a74181449f873e0f2224ec49f08c61272652c2e30605) (q (ReplayFast.packedGroup 6 0x3ac0914e9b846603b474d4d8182ce3602709c48d1c253b4624682e70c42396c1814ecf85960bea2a9c55b0aa53b3624584989d9706c434882f70b423304710c2351c413b262d08d4884df32ac35886ad08da09bc38f4ec7889a1272762c4991a4e1aba704c2ef1c11380e2498e029d87119423182e70c421e043574ec19a6a126a75fc6050d4d3af615f82b30296079a710c2170436020c7104ebb85760ac4113857b03d53ae61ee80c09d6f018c6bd4eb58b0633b23cbc6390f2d3a5e17c84931a921aec2ce87969a970be46a541e3807a078c0ae43bb877611fa13cc4df1d2d09de13c82a504ed3ace0688dfc9d6333ac6ff4d1780b6345a550c45708aa11445504eaf89e2198428c4ead848a0522755c05706693aa63b985189acb35940b14ea786ce34c2673c4d50066339a27bc05709ed35b60098d6c99cf0c6c6738d569d4b344c3ab4ea389920c6a67bccf70d393a862e684d70b113a7e28285aa8ed71dac6ab46f789aa00cc37b8d569d3b1c343964e9189c200ec1c38e9099f733ec2c34e9b852a098a74cc04b066d3a5e2a08d669d2b0c3c18883969d2713c433285189d230f041974e8f8c061a8a746c4af0b19051e3b581469d173424744c37906ee0672355c2d90d553a1e2b3857309813a1627084df08253a0e2418e2e9d0312443218105087d17d616f8e6b19da17d4654471b85fe1c6c3954e7f8d2a151c23f4e7d81fa040c00f4e7b87d215dc1fb845906420a7c209849f1a7d39e61fb84449cef0fdc22c8414995315c42b284c08bfb17f430784c08abf122c7078d270931154e2af8553195139d6244848b14f1383e1758e0e9ce7127406086e78dce1da214fc52106720e4a0e6c0a1024507260e6829f039139c61f783d0991731fc5bf8353191539be3018e6a9cdb05b41464ca99952145a735c2df0d4539a66fd847e9c870b2c7214e6785ee087631d848f0d75086610e82bb043139962bb83c89cc7059c1464e5f8b42397a730c01f09760e8a72fc2f70d79397617e8e5b860a1aba72cc21b02fa087a72bc71103f1395624187329ca7069c3b34e5187fe0362727c47d05893936242869c9c9717947024e158cd238543574e498c7a1aea3cfc7ad0f3e3844723c4630d39391627384e30d4d383e2458e0e9c87069c0e54e4185be33b23a6c4850e9938fe30286a29c7b05c46c04e3b8aea15a42604e27891a389a70dc2e70d5d1e063a9842a8eff1dfc2de846b1c361e0271cc7250f2138de2c986b09c6b08cc1314e33999a1a6a718c16d050d38be17e8e2d99761a723c7c2750f1e1aba38bc2d10e2e1a6a715ccab0d6138a611c83fb01b11e4e36887929c4f18843574e2582960982711c3f708793886031801e9c3f164c3bf4e1d87ba1dba3bfc77f0d61386e39083b29c33112c24e47178e2e092a70bc7ab195a1cca70ac6cb0f591006200847e9c2718c43574e1185d6383e31186ae8ea71d4c3d74e0d8a1636aa705c3a308fd1d1e3d08747076538260b382148f2b0e043ca4e0789fe058a702c0d1047d37860318de09c070be435d4d9787ba365a700c0651a3136ce2588db29b2f365c18d4dff89aa378a6fec5e1047d37ee0438d2e9bf31ca417f4df783760b126e5c5490375008601080471b9537d62d983ec8eb70dd43ad433589de16e419a438589b60e143adc03f0eb537b626d8dec9be701a43bc4df1873e15326f7c233051537b61bb832e9bab375403e4dd1883a118219acdd1066937ae18d8ce50a2d37a639e86c702911d163a283369bcf13546ab8ce71b9d37966cd83369bc700cc6e74de1842614246804ddf85e20a2a6e4c4f30ee6356419a405580aa37226eec1d90a8a3672360c4990d821d7a6edc11d04c9376611d85e69b4f06e42604da38a92367604281ba95ff115457f47a98a0a1ea257fc44d15fd365e39a8d6b9ab235aa6c7c2f30589360e27085848e7f132439f40e781ce03626b8c03b0a3b017c03e451b9b460cda250c51d0942146a3cac05f0f29352e249812e9a7b0e840474d319a5a1324018877519d6373a696c4c90a2d348e6b587078e0e36a2682c4e1065d338e27981ee99bb0cbc20c47a999b6194a3a2c7450e12058a3cec50f068d1e5628183468d3f137c34f478b819e360a3c2c00d1a59110e28284428ee314346b8476f8d1634c227bc4f71b4d1d9e1698d8e8ecb04ec682475b861e3672333c35b0ccd1d661878d968eaf04c4691474d8d1634f2355c68f1a950c5e24686aa828b04c40a241438262050a0a4c13102910c1e183831686330c1c18c431f860e0c7a19bc309066d058e099816282c304cc0b046ad8d1a1ab2359c68d0d651abe34686ae8e93088466e47338d16338a34dc68b0d351a76345869c8d631a3435840818e660202373c7330dcd1c963b387648de71d9c37946c58e4a1b1236cc7250db11d0e3ad87428dbf1d6c36f47478f0a1d22371c7850dc51b063ce86c0855f1e7415747218f3a1d1a238c7a908e103363d480cc8e331ea438c46e98f161d32000c7950001128e3b884a28db71dbc25144718eae11c2360c75908e10abe39082ae819b1ba406640818db60202000c6c100011b1636280009b6b01446da4da980ae36a2134c31104d113a609c84e88bcf1a4c2f34147899e051a6b5c0571ad534be1898d2e868701a41a141bb827a06ea35cc6910d711aee34886ba8d7b) (ReplayFast.packedGroup 6 0x4ba7a9c0f702251c4e1148c3083ff07fc389872d1d9d3bb629d860b1dd914be2978d4915d13d2e15f82b51b4d3c9e1cb8f2707313bc615f82b504c136e6057801e99a702c40b4821e8a5f2ba44ff824f05ee16947a9852f1c061ad47ab84a9095612b46dc8f4b0cb23bc427184d718620834105819f00f61a446694ef182a614cc7784f4b84660bdc3488f4a9b7312b425584a90d6a169417b869109ce1364618820d0416081c0cf807b1b721964669c12f1cfa10dc6694db98d2208cc6dc4f578b46169417b86911eae08dc7a5cc31040e36e2297cae913fe093c2974efb85c60c023f0c7df0fc21302297c5a31df614bc2c384df09c6135c34482651e96117431e8c31041a082c0cf8d171a9514be17b8d2b1ea6168c2d28f570a5e18240a98ef09eaf1a442b982d719ad3d5645088a509813d4e2c88efb0b160fb41668f4f1afe1dbc64e8f518ab225d27a7cac51e02261a695c2370bf234aa77dcefb1a91349631d8d249e9b2bdc7268abc9e9308d400f4efb9df60bdc3488f490b023d327a4c5a30b4a0bdc348887b1e913d360d882d5014633040f6825302453bee1108efa9e9718243404f4985aa330466b823709813bee2d185a503620b5417b86911df6161426f815904ca04740f24efb83620b540f3813902b2330411b857390f61302127c24f14d5159e1908efb08250c1e05380bc849f2ba44ff84e1060e093c7648f491a9215cc2b386910b3a124c17c8e030bc70b5c66b8cc5098208dc2f182c51e7e11fa7a4cec90a9e0b3418187290e1632b434e8485137625d40768e4305ae02440914f478de20452787c64d1e1d3d160db801e9e8705a405882189e830fcc21546cf8d9e1cba127cae913fe13841838ec9049d3cfe1cf83a103753cf61908394849f14e424982f91a921a442cc859d049d3cee0db821e9e730bdc348864d0c8e369a79ac03f0735369e66b8da705891e2e7808ab2849f0b5c66b80ed024633146d182c5049e08dc79884c08ddf0b943c5430794d60c1c3778cc38b8e35223c5c2e313491bbe3778d488eb3006405946ef9e6a16742d085c50b860b5434882f91c06335c6618d4b05020d240bb814b033a01e43ac8393086a1bbc3c581068eb30a042b4830f0eb238ec3c58645020d330e17c8e030b3a16842e18575198637840a5819d00f202cc044808319953cde11b82c49e6b16742e285c305aa1a4417c8e0319ae18cc33b8e3b1e670c3c1888392860f089c1834f31864e184c2754f2f8952129432c4cc385aa1a441198647058a06cc0da8d6d01650c1e29c834b0bb60fa41668cc305263cbc6a08cbb060d3cbe16689a513760b8c24282ff0e5232b434d85e901da3bf2661c2d50d220bdc11181b11986079a796cd791e5a01941cc4f2d80b235e2795c015020d3b6e2f184c089c313845354e9587360e4c02f8cf890cb01646a544e1859a3a542a7829909c2162c1818729195a1a642f48293064203b473b841907f2380c76d8d4889c3153c16683030e5232b434c869d0bd21214149814b05aa3be4432886701da099c7018d49046e14142a086590982138473b4f2581462b1278dc3ed1afe310274ac2cd05323c6c1818729195a0a4c74a82291e493ca619083c89d2b0a4c78d83030e5232b4166869105ee3c940c881930926380c6a48207041a04bc16b84438692141466b82c5046e196421a83971d2a0e642218f2786460fb2792cc4d1c0635242828ae31c9a15644ba832101da39dc32c86ef07f2106278fc08903753c6e166834b05aa0c0c39387290e3232b478d829302960c1c78f8f211e47028c0f681b51c063a7c6a44f21859a3934348886510ce28bc171849305f2380c6a485050e77185c16a80ed02461cec0ee4f1f859a273c17284931c0635242828f1f1df22b1278fc6171492229445082d5090a1a6c2f480ed0246099c39dc09b013e08ac11b823504ea196400f80f106761164711430782960b540de8ebd189a07a40f38c09023a04f40da84cf1c06352413381450a0a17a43ac86fd0d3630cc39d8485060d3c7628281b50b553c6e34882f70362088416a81e7049e0b1278cc4930d713c5e07681229e2b03dc57b4f138b4a1302788cee30d393c3e32384c09e1b0fb46bb4ebf8ac23afa785c097018137c60da8df09ddf117c7774f0985c63332783c2db014607aa782c63d1c053c0e2c88d489e030b343a687670f4a0a9c3984eff85e20b1277ec2d50296089c75e8266995f155c1ee8caf1c993bee23c83c89df30b540768ef78146048a726c5571c993bd622f80ed1ddd3bce0db8e089de30c8c2754eef8642106a776c45f0d1138de16b8e369dd703b41324ee989823b740b982889dcf15646364ee582a61302771c7a51dc31b441814edf8282072276ec6370c82130275fc09703953ace08e825e9bbf08cc6ef4eaf8296068a756c2d5044605640d881e69d57166c2cf84c09b2f0f8c6cb4d298d1a34a274dc3571d553a0e1668e829cc30c4c730433586ae0cd271bc60b1d3538961768e369c27131c7574de789a63ab208dc2d51c4904660198de6819b0464066408182360202703c2eb1c2532f616c8ebe8f3b015c70344d186d21342274c2cd1979078e27181e284ab0954759406b80d61e72021c04309d13b6e28286589db3048c2088e709daf12041ec849a9a2334441e381e49dab05b402c819c9da7))) (q (ReplayFast.packedGroup 6 0x50e2468e2481eb073c0658c3102960b3417383010e5232b43938cab05aa03d477c80ed1e2e0fc413281df18c217a4636869b0756118c7928e25137503d60a58c0d037a09041a580f516d603b408c826517b63154205810f18cd03d61a58c31059a0b9c1808727195606540bf8c6b1836132c27a81450dea343c6ac87750a32389c6ae811918b60de462a40cb85aa052c065823305263bf2065c6ef059a0bec394814b0482006434582d5037a03d461882991656302477c80ed1e2e2f5c04f802f02861bec37680e101960abc0d28f6b1a0a079a07ac6ef039e0b3417d8729195a052c1208019075a0a640c9819102fa1d640e782cd05f61ca4656872d0dc61c9c120801905aa06f47568b8b16222c3c5ad8b5d0996144c27a81450dea1be42d786dd03a203d21d6c6ef039e0b3417d872b0de21ca4656814b0482006416a83ad1d96219c0378ae900ea1a44552885310aa393424982f9151e1d9416280a3033e08dc65b85310a4a15bc26048678296219a765c2d503a3074478b48678c162dac132819501b6219c3444ead9492393477c8a2e960f036c433c447022d0eb637781cf059a0bec3948cad048200641d6875980ea2a947268ef9151d0eb60e786ef059a0bec3948cad029630345988b2f0e5a1b8c393824100320b540de8b6b032a05fc6358c1b099613d40a286f50df216bc36e83ad0a2603d415f87591e2d144e5838b090a262aa207ac7190d16380c17c8617058a08ac07a871e875b29245128513149503d613a80f101ea352c0b180a7035a02f4061802b075a026212cc2d51dee028c12c81e48b8715d475641cf95ce073c11181b104820b340a58ccb013e170c14c85371aa600641738ccd01da219a2e1c1cf0362088c16a814b03ce153c66580a30b860b3476582e705fe1c9c3948cab195a3da634e8463090a1abc5178623158d3b2e0e782230b8606c4665809f01460b540a581e7048200646888ecb05c60b346668f689d97088c41288231d96293a7b4c2d503ce153c7b44f6b85aa079c2a782cd06061ca46568f698d3203b42f4841908360fdc2304f65813e07920f9c643020a0a2a0e7cae703e60b9c113814b059a16cc0de82411eca073c17f834b0a721c9c6558c091892132c0a28d0f0eea145c27884ef0d5907ce0f98f6585260b540a582331dfb03b412f41f3848200640e7c6ef059a0bfc3948cad0e561bc439686e3044e1a2c16a8ef901da3c5c4338091013e3bf424289bb151e01d405e80c516c62cac0c1819700fa3054624805b03e63d940e78bf29dfb1a7434d854f0bd23bf27b3c6e30de20454076830781e2048c6a58091060d0eb624283ad0d393d96512836d07ae045c51780db1ded170e17781b105aa052c149816703ce337c2e1819a9ec7124c17c87649ec308d4067825e9ebf0b3434d4f5d8c9e1afa7acc6051cd53d5e23686ae9e630fc46304f2d974202d45dd4f2387ba164c2de4ee383ea1ab200ec01d03893af605a8b6a9d67156c5644e978c12054c1324e438af607a26fccd490b323a5a6f0ce4305961c2c6fc46a5998a1a920a8c15104bd1d963b28de11e3138862bb8cec9bb70ae415f8e20855b0b5411082ac9b731a540da82c482b30b540ac860904c109be13781fa9a5716442ea46cf8d9e030a433c2d5044e0ab60a582ac8d6f185c70142ad84be099475e85e90d6d09ce29b82270296066a0fac2ad03ea09ca35ac235198115ce0588db88a5f03a40e641cf84da0aba00ec14104bd006657489ff049e14bc35a8019003a073c6a444378bd21a6a0e7c2d705f2124c3488599039e0b140dd800d002a0224046812f020e11fc21b8e02839f08dc17c84930b3a16643488e03039e14ac0a98c310b8e3cc20e7c2d719ae1f842f184c11e02219a00ec01d0ae635242ce82f90d220b5416281b519ae124c70181cf0bbe184c7ab41cf85aa09840e78c308eb30b540ea8eb28ae735242ce8599046e0afc17c869105aa335c70186590eb23b8c2b94759857e16742cc823705f21a4416a8cd70926027c04d8e69198a39f421784c11c76352c295815903ce172c796401d85f21a4416a8cd7092634ac6a485990b3a376c7ac86091d2e00743ac4ddb85f234ac34882d519ae0afc11a87590c1205646ed8ee28eb3380c31d8d490b3a166417c84931ada1d64790c107025d3b8e16a857502b207b23accd490b3a166474b8d6d0eb139a60518e689caf0b946a081a71cae1c9a00cc0191a913a560598d4a80333b8c249859d0b320bcc119869105ae335c1628da303760064044808d025e04147908e031e1e14ac61885cb02a63a542728ef09e43100c0914ee3892616742cc82f304660b3434882d519ae380c3238f590bd23b8c179869105aa335c24985990d32153c6628f0f0a5605647984f1d81c603a400f4eed8bd219a20adc01f01d2056c12f4d7d86420f4239dc2d71af91ade2a786988d6b14bc7648ae88a5f093c4ff8ae90a5e3bb46a48e031e3a1c4c61886910d6e1ad4282873b02963c842f48eea9e43052c16a82cd0dde0c043948cad0d32153c79182cd0dde0c043948cad0e4e1c647904f5b85aa0afc12981e48e770b3437783010e4e1c6445088a5149230c439d82289e3b380c35b86910e2608cc16a8f1d05893d6616a826102b23d5e66284c08ecb05dc3b280631a953bb64ff824f1dd937866f0876500ce) (q (ReplayFast.packedGroup 6 0x740658843107e286465b8a810a5e15040e4cf771e2d06a63c2801d0196090411286890352286403a8a251ed600620d4c7850532007411282d714d6182c17a81a915d21a442498e031a92335c66286390b463b8a0d4c2cd05c60c04394870b195a182c0d4852f074a1c9c655801d05ea0b5c7038b3119ae3de409281291ef63e0a0d4c2cd05ae032c7a78e4d1e2e03b44ba809104ca156476f40ad85a6393465787670f4206a4371870d1c92072405684cb0292343c37046898f0a1a2450c80cb003a089452482411ed6293c00c8a2514b20fbc1f18b829ed729244ae8559059a0a641738ddb0e4e1ca46558cad0c161a7423186af0c2e03b4340818b04c91a263448784960f0bd416b82051ed51a2653582cd05c60c0439586f10c160a645b5819503121a2458382649f0f162c65b82cd1e9e0b8c1808729195a39347738974996f259c53d8a5f05a6025c72683dd196e1e827b5cf6b05893e1619c83989f07331473e8ad89f03381c7bc4f7f85ea0b5c102812d1ed6064458882c49ef321dc7bc4f7d9cfa3dee0db809d1a7934160df86988f0b30c41498ae71a0a007461882410f0a1aa4764824f07de310405d80b917422eec08e812510a934165738f7b0d5230c4120824f1a093dee57387859ef62cb4065897d14d60c0c780872719562ba400e8a3b1c0e0bd416b8cd710f62b947bc8ab315b2188c094852f1e2e314c3c28e7c9eef027473e8f769ef70a646184f7990f62b645598f7785ea124409780b1015e14bc7b5801f01c639427bac4b7095e19627b9c45907ee3dc619084149edf007c2b981b70df538f60808e3c9edb137c2c34f6b846a0b0409f852f1ed333142b94f67994e1ac27aac13d0276085a7a3c4e30b0d3cde39b826102a63d526e5c16b043117e611986090bf23ba239bc6950e6d2e6e1fb84590642104a4b8c10101f6007a3b2c6931e6d1d660448dca8ea7335c18346a58eb21d9405a80b91735150653a84271c0e03dc7a387ac860f390435285411a910076355801c831f33b42b586a4803b00741498ae7003a1d4c0c786a90482093c4df8a6b0dde0c1c03a8a96860f25c416982fb0e561bc439686e305ae2b9454b8457022e045406d830694b30b5c52c4d1190ca01f2297c2d70a5d341616b8b6314b3219452c418f95ce2ba451d8753137e34440d382d30d16341400e82d7031e061c53583030e4e1ca46558cad15ca3844231846d0d361c7c2f4822b1699063e3458d05003a2cac53583030e4e1ca4655826f0e3e32b42c8859304562b8c16b8ae51c22118c34d869d0bd2153c2e9818f16991d4e14c801c884f29f42288a7482a31d4c21340e985ae03a40a8473b8c221cea765c2330c7a144c16286bf0a1215246c94eb98a7601f24b8c2d7019626244b389711a821cb4395807508ae3d9a724c0971d7107ce17881f29b4703dc3c047138f4a1c4c3688ddb14311e66305873a8e271e643d28cab0da2381c6ed8a748bc7182c765401d85ae007434885e31c820be46a48cd70a821a922f1c0cb0bc61c4a62ec2f31c91178e535801d0d221aa406582d70482124c17c8d491c0616642ce8d111b463d8c573801918ba178c2968153033e2194297807c98bb006462e4da39a920b5c34882f904660b146d18f1698bb0fac62e8ab30b8e0f5c6144c5d87d62acc2b08c5d07af0f5c54b401d8d562ba44df801d019625f453582cb034e0bb43468ddb0e4e1cec1158b2f0e3d3bfe0348106803b2ba457380cb137e25f42f481a705a60bb434682d714d6376c39387290e1632b434d84690e3e08ac78b82d70122047400e411b85e2046a77ec2331dfd3b9613082c5028206940e34ee381da1cec13282371dc93b2e0768cb28393025c2b081c89d5b3cfc1624e318aee1a9a137c2ed0e2209ba6edc2e7060137161748cab0e323b8c38f4d97834e0712659c45b19653576248812e9aa71244082812e9a23032c4be4d0585d20bb45274ccd8a1a1952665c47b08292d3e05d8b4e996f1b8c06247838f060c0a5dcc49319892e3e2bc8e408eff0f7417685930efd1a963478e031a92124c28286a48f071e0c39642518d1e0b547358e4104b609446e2812282af0b540ab8f6481971aac0654b618b2631c25a6c0ed04cd2d1e525862114892c3e1a88b76954b08cc1434a5980fa00d478b486580b621924e7cb6300b22eea433cb6310ab2f5c0848bf290a73cb45b14765969a2e3c05d8bb88eb32d345a380b716c11bee162847d011d1bd61768e268dbb094c162453d9b5a35e2292c2d502ae03a412f40cb819629aa289c2330c7a0a2225cc5ad18e10eb603a8a58855b3d8412cc05b020d07d60038106839f05cc10b405d8346066c02e8d7a8237040471840f589aa00cc6cb40cb95ce032c0d882cd05aa03d4173811b05fe1c9c3948cab195a052c11082990526079c12c854f1ed1046e07a82e701960b3466680ed055903d606581b105aa090400c80f50296088414c81e704b234447b540f58482006406581b1039e0b540a5822103ce332c051809f1aa6135c2c284b9097612bc2a0853d1bb6182c08d40cb859a073c16a80cb05ce0c043938729195632b407a814b05320a4c0fa8e4d0a260eb451d45139df226ea1d6c5930d5a188c57241f58e3232ac17382cd0d16273c5818a491c22188c076846308da1ab434d81f50bd21c7c0e8c22b04cd) (ReplayFast.packedGroup 6 0x2b8c4df801d13fe29ac1818727195638942318729195a0b24015854f0d3a2b9a015ca6b05920b9c18187271956164c35686171c4a118c0a1872d0e5232b411482db00561a3432f84b9030e064c0658bc304de18bc3158135034a06bc0f6809103ba2b240af877e83bb1a6c7a685e908b619fa0afc6cd0dc622b456483dd0aaa03142df86c300ea3aa2065c72705b61a3405181ed034a09bc51d409999561a347ab8dc4805739bc5358297003a0c0c61887270e521c54656802a80ff0b3434e402b85ce0a5c65589c90c2e08a459780cb045607742a781db03be30345d7809900560b3434e899914b22822015ccab05ce1a34164871f00fe00ac34e8463090a1ac44dd859315890266178815f13a100ae01582db037a0e9477b809901b61b7c12586fd09a6355a0eec29704520b9c4e489ff052e31b430b80cb045606f4164824d03ba060429d8195051a0fc45b5812518c202e45e041dd8c2e197c6358681098a13c42f4824b049200bc3ab8d0f0eea14546cf85bb06963cc2065c2f116620774144828b175e05fc09280ca849b185c16d82971dee028c06d824d0302062c19981ec849b2ebc63686170cbe31ac34084c509e217a476c824d06961bfa4e4cc750c862bdc4e44f5d8c2e19fa7a9c6350c7e38ea7a8c1a7059e0aba7a7c57b1e0d3d1e03a8a249e8b0a5c6c04f3b81b6092a0e3c70b055e090c0e34f37832a30c20a2c1450aae3d420a2c145130d3ad616e8eb49e270b74162474985ee06c434882c50e9217942704ee9852e0a221f1c3e307de3102773c14f03d1391e1e78e4707993b7e04583a29d7b005400780b29d7301946bc41fd8c7607f2723c32107dd38f66c384169b7711fc1de84189b5f11447a945e18bc218526bec22d0491337e110816705de337a6b9c2e71ecd33ee5b18ba10176310265bc2f5096a12ec2d38f54995f3ae40cc423d8d2608f41624bc3945e29247268a4c977b0b246ed4bb18c4219a25adc2d11c991de629d87789393185c32186af091a27225a8c1390276066a5a5c5930b5a313a5a3c9bf1613164c571479f81ee1e7a100c239051507f622d8d9882bf0bb43888cab160a2c242c98d53020a029c100815f03f92c26582814315f52bde17686af0d5a12342c98af6960f164c6274a4f85c60b9c52746e58dca0c0a0e0c1c10e3d2bf61dd841294fb177c32a46018afa18043504a7585e63d7252cc4631c49292e30186a0948b000c05948af85e2354a421c8431c1122960df82489143153c2e94843857e36021fcc3fb07f208fa412c2e31d9d1e8610887588f3f0bac3188d731c0d1e1626f8cfa8d6708ec2fb85e68407080c1994201851a36bc30b8afb091a1aca0fec201054e07f23b3c3e91af91d467b884791a891c6e19584ea8e271c6c667470d8c0e17dc27045c98b923522370c10b0cd11a2630384c08c830c5418784128c7318e45a38a4e8c7318e4584862715f918e6311863115f117e65d38b65016a2ef22a0c2cb038d13862d18f1283eb08240fa80a489670494433444397862ec405a8b7c84c7098c0208260884f04b47b4424f9afe2b8a104c00d000602920d4c65718e9056e5d780cb9d7a2f0200ec6ab003902b657183e3152d00760568293003a02b411982ef01960b5c39b88af11561e1471e81a90d2208241628aa5051206dc07d815b1e1d06a600e80ad046638f417780cb05ae1cdc45788ab02ce36040748289024a041407d8f6f035204742fc8262819702b414982d7003a02b41198e3d01960bbc3c281671b0203a41448125020a03ec0e481a9835212fc25a8652835306a432984bd1e8a1d920d4c4b30a0a3cec00f40cb85ae02b414a801d04661e140658d81044a04a414a82ef0466059c14486370c821cdc0d482611e6e04e40a98f4709821f846628559167d06a614a82ef04660a2431b86410e6e3db430481a91dce1f820e4c6911b7635220d4c2ef114a228477441458ac22b12056cae70f0a00740d48145039202b418187270e5232ac656824f0886109c51d44438a5e0bd416b86910926380c6a48cd7198a2c1c10385a51a963dec3b28e7d0cb1109e3c281a9028a02b40e483030e4e32ac3948cad059a032c574897d15ca2b8c70885591c8d093e16680cb0482162c7a78e4d12ea28bc563855900ea1a746368a8f08c6384412740ad81960724037801d05ea0b5c0f8824112ce210c41f83ad14f601cc0388559015a297c21386910926380c6a484e1160e081c2d185a518da352c3b284c109ae110a213c0cb12ce0b4c53e83ad14322ba4311879f01da0c843a88e77084e1c4c53a869d01ee1234232842a8393089400e4145803a06a417a82d70f0a090411281450d521a447018d4919ae083410385a51a961d941a48659086a072400c83ef14b22dec5c48b8306aa2a5a0e4c01d0196210c65b852f1ef9051600e8785044a06a416b80cb0a8205144ae8823104a292c5278f011da228bc522852f039105163c2801d035208942a083030e5232b40f880cb048218e43448f7f02fa064c0c8818716a22d745c58b5b009e13d426581630e06343c0a28149012a00bc5a5811d16ad1a260658785003a06a4112854106061ca46568639074a1c9c65582f505ae2dac598818919ae1a247c08ae88d1314bc16b812502523dec02d8f61198a007a31cc2cd0b163e1c7a781911c9a3d445c6454185ae)))) (q (q (ReplayFast.packedGroup 6 0x124c3488cd7060e0b1466281c90a9213e42618531037607c410783491892305461d84f50f3a16bc3b9851906960f8a0a2c58b028a0fb41278c3e82bf003400a814785f23c1410e8106815b00ac17c80ad05b608846a48e03003a05b40a38d4b1d3e057c6dc416d80560be405682db04423524701816d04f60fc20b6c02b0d22380c6a482f9015a088400e82db028e352c282849303562ebc0b6818903b62dac05d8c611d3e0fb42a38ef7080e0f3a0b6c22102da0a1c15f8d2082db08840b6853c8357028c0d5414785b6051a141cf15149109be27a8ea50a31032e50c8a4d019628ba0e4c1c91491082e50589d114fe0b941648712839329ec58282cd09a5057e75e824c828f06541f840ad80560be42498d491c0608a400e820d025e02b40a382810535051e01582f90452124c6a4820d025e380c00e81950392051c0af4195850609ba0afc12102b5051e01582291c060be42498d49041a04bc1a4820b03e200740c4815f032a09bc0e482df024233846068c1b175e316c63681470f39065601582f909263524114820d025e168c70185050c8e0a0c3f081c905be04846708c0d175e070c636415f832a00ac70182f909263524106812f0692082c0f885050952057c32c841d086a319c5e08c1b18d6316c1ad804f09ea1d120afc02b05f2124c6a4820d025e380c1418323039204840af4323895a12ac1f783ed00f63dec4b840ad805608a470182f909263524106812f069203c42d1801d0a0a185c3488f05043a09bc0e482c7023e331427c85310646061c0c886770ce23c9c1f780ad181e15541d68f468aab2dfc5aa8b7716fa2e04122835b13d90eb603a83ad097227b227cc6330f2e35b400d8106864700ac701801d05f2124c6a48229041a04bc782826f0392048410e815b04b2001c298802b1c06007417c84931a9208a4106812f1e0a09bc0e4811f0242087432f85a304161a44432807d04b2005406a847f07460c8c27c815f82be2f0227cc38d183631546358bdb1ba6319a269ca7b141212e61718712884f0014522424784f6091c1f8cdb91d3d0f766628edb08fd0d162b98e9e831f1a4466b818e84df034c1264205848e0812126c5e5047d091e348827b05020b141088d4a840b1a4413d8281058a1d646a54203994e381a0eec2db1ded06ae1f681aa83a70b6c04f8ed28357093c630415f975e02dc63040f989223662015c02b15d1014e0fb8c14805729ac015801d02be014c07c8221035606be14d8c3083573ad4720854f19be164457183030e5a1b346bf85bc81f3057c0298eb51c8239ac2f482df0d1e29ac101801d0a9e0c0c39686cd01f21ca438a81df03a6048c06d80c9045608b416281ab05e226947918a2e83570bc452440f99332282479189f681930b241254053803a27fc535802b019200740af8e6b04060b9c18187290e2a1c9c65585e905922b94713805315b1032600e89ff14d600ac0af83030e561b2c39487150e4e1c6473585e9059203245728a3b045a188c12586e1199d032653582c915c600ac181872d0dc61ca438a87271956057c73582df0d1e0b9c11482f519ae17a4572897d1c4e2b646a980a7040a39241628ab3045608e4125842701b60732029c1f118620a6c1358167020a30545f981dd02c2014c382834501f208bc064824a82bf29ac015801d02be06ac0d78303165a1ca438a8cad040606c416d82f5058a08ac57382cd1c9a27fc1238ab2840716b45a38c4e835f0b6c173801d14122c1458182c91bb617bc3938729195632b4399869908c612142a786b11e4a33545a341ab803a27fc5718ae706061c9c6558729195a088457289bf14b21cca0afca6b005600740d5815f040627fa0afcb2b06061ca465687150e4e32ac00e858f05ce1a3450488a3160a2c0c4c3873309d2118c2a8855d02be384470d86b11492187c5a38b0902ce06bc60a41ab803a27fc535802b0356080e1738ae712fa15642748ae4835708a40f883030e5232b438a8727195600742c782e70d1a282444f88a3160a2c0c4c384e90e6615742a8846308d2384470d815f1492187c0d58167049a06bc0c881930eea308c5ae80750a2d00ae5748e6f14d6080c015801d04de2b8c1818b2d0e521c5465682f507ba0b6c0d882c5045627fc0d882c9048e2b9c7268ab287bb2b8c181872719562cb451d8e0712fa2b9c56c85590922313422d83f70f1611fc742839f0b0d091e16d80a31dee079406d8141048d05160a28eb3131509be535801d005608842c7820315c609bc0c98ae706061ca46568727195628ec703897d15b2156422d869d0d32118c2f48f5d1c3509be00e82210b1e2b9c181872d0d9a1ca4656872719560884137869d0d32118c2f48e1b0c2e1a0c340845f0a2202b42e04333824a10fa146c2c90596253a10fc2391e89080e737802b052e29ac0d5c01d035630c4110858f06061ca46568727195630c4110820308c62b9c137869c84070bbc0b382e71c361ac430b85911cc6080c092821e84df15644be41ab82ce306c13582e70d1a00745048b0505920bfc3938729195607740f881610e0632b438a88a302662cbc6188221130e09346a885f10bd6071c0d581ae849b15742a8815f0ed9077627c84fd0d5906be0998dc102c1057e11885eb114a1c7a015ce6f0055050e0ef822881970b3470e402b937e00ac5a58ae28057) (q (ReplayFast.packedGroup 6 0xb3439982a58e2e1e9415287309a431e4c33641c985ce072267bc30f062a1052671c2df0245334e18783150c2210620e4c2c9039133163478cc499830b3477d4c4585ce1b7a61bc5cb1a91144e1798512892b0f6c24d40bf81e2042409780a7017d0c4e693849483030c4c1878e6480ef01dc61b400b801606025f6c48f08fd2c3e301864083030c3c188818089a30b34268849c93db0c4418a89ec80270dac587400b8696004c005807c912f14ec1c9485188aa113444b46d7889a214218dc0351e6901de622842517d9009e1b884c9004e0c6c36b807698fb1294257858880ef011c05c837100ed308e265851698370b4c2ac84830d3930362108b1c980711541c246c7841a1b1a5e1c5b71b21169e68185a6975f14d4799450d8d261a44286827f0ca92ea659e8661168516c654f85931531158e29f85b50ac5169e34a86910a0e16c42e585a6914b120c4524b2b8d261a4433b850b0862194a39ecb31030e2cb22d8c69505860af434885071c0208542d847078d261a443298655083a09ac36cc70716ed1b5626285b50a291b1e34a86910a0e16c233ac0570a0119ce1ec85571431094e1298e048cdf13d428c450189ea3592268cd351df50e16173848316550dde2c98d2886bb0b4c2ac8a18869f0b546608db90b5506060c0834f16f50d561aa835d19220d6464c435d86ba0dbc646435597122e0c1aa8b7a869f31ec1b48c90830306045c48353190906061a7835d16e9008633a867318ce00840c0834b06ba316c21c8500804319d401081819e6e2daa010c6730cea319c28084d10cea008462d83770871008633a81810042306a0c0c675030230c2010c4d10cea00846b586d48043012c0928bc11862008463080b9070a062c6064385804a01da010c38500422eba268c67509a230c2280c10d17f1134633a8c550ce6319c3378c7317522dac268873d0d8e1b640138501031606046068a4518362f6c0248077021a2fe408e812502b52ea633a8f3696ef13fc6b445018cea31543398c670a020d2c5bb4b8585ce123472d874897030b9c2468e5c87e3122c1f88e1a96ef0d3c1b48b6b1b56316a5b8c3ef19312d7623c841296ab01d45c44b4b9d0a161434a8dc6968f08b43cf48a589160b344524b2b859a34dc7664b098f1a3d7a582c2cd0ab238b47674b038b7a1b343b14af78aee292a571c45509390df61be82fe958b368c703437d86fa1cba556c49d1a6a376a53fc57d0c1a1a9a53dc2c905fd29de244844b0931296617686de8a270a5428943d787b60f5a526c2f519a509ce14c82729493182c77a4a45805e379a380c0570e0128662418cf694130bac4ce49ed8c8610ea48cc48b123212621a3c433068d26a617382e505c626a24f1cb7106c62e124e7c2d30d352726158828a934f1d34467434780d20d1a4ccc417082a184c01f832e930f11542298aac924711e420b43f187e21eba48cce2b0eb9235e2458e1a915b122c452c2e71a71228e24e889f9a6a0c0a3a9c1390ea5215622f83988fc30b5c78b478b88a61e2a3d0c3fb01cd1e2e22a89188cd701d408a4237846e19aa3bfc36b18f91df6245849a8eb319542224753827a079a3a4c2cd1bb51d166968ce51d451c4e2918d008e0b0c0c2458ec08dff188c3188a768dfb0b9c1f146e199d21a6a36fc48b1d89155609c85548d9f0cbc00484c081cf08d407346a9895a12ec2c64699894a3a32344c61304c119ae2ff85e68b83120c24089228b7f115422684531545155609d81988a7b1a441198d8e8a63049406c44f989923a6a269c2cb059a1f92261c48309022992203c2d719ae3d2416243f18e4a126a1f1c2cd1c650eb65ce81c318050e2617189a686fb1c9424e432388aa19aa183cc2b16be043c5e9428385960b3446b427b8d9e0c0a127cbbf16ce02d45d442478cd238e424e420f801a3caa105c5f70d11081617381c9994e389a0c7c2f9031d02b6056812e835734fc35141778bd21a8a0afc5e91e7505162738614819731845d780bb16d502b60ca82c480530a6474b4019803a02b400c81af019600a206bc14d1ec9032e16d802b015a352417c8e03048e30c200cc01900560be410e8f050d2200a416d8cd7015a35242498e03198a2fcc14180cb0e923c6a065c0ad0056352400c8d4b17e630c40148e030cee311c05382db0a0a04344e78b63031a14f200cc02b05f20874782802905b600740b680ad1c06352428285910c2e124c34886a901e206546dc82c5036205dc66281c909f2053c298819b033a19c44328d1704b23bdc003807d181231445eb80cb048a082c00c89e28053007401580ad1a920be470180d718620a6c102827f04d6350c1408121023e30545d08bd700520514624819710cd05165f98bd70efa1c0c675885502162d8c623818d08c230241a583890996373c61940d7815a00ac701815f01ae047c5f98bd7021630c433b8c4681af00ac7828d4902be352c3d08e030c660be410e8691092602b40b68cc5003a335c162824d01a2005400780d717e60a0c05984e1028a14c4624812308fe0efc1dc8c4d0b7631020b6c2f90d220b7c3a9415f824a02b401582f90cbe3c1410e815f0242047c5dd8f2d17422f5c5b180b710ca0964620800700fa14ec1c6837d070e31246238c3b19c630ca0afc02b02be0be410e8f050cbe0074701819501e202b46a485050c2e) (ReplayFast.packedGroup 6 0xcdc59e402180d62cd439e8b23099602ec59d835b00422d1420f8665063900860108b4100d62cd405d8b3b06b62cc434880550a1a2c9438384a5019e195c1358281181a1b62067c06b166a00845a080bb16760d6c39e8b23165a13cc598841d16ee064408c8025162101561ad84f30e7a2c8c265865f0ce214645a187750ee6343c6ac8a4500aa36d458d8b1d1632033c14080610e02041c592841d03063a64588402180d62cd405d8b3b06b613cc598869308ee1a4423d8021164a14240a4877104fe060c338865d16222d0c20e8e991b36199a0a4c00b0d2a01ac59a80bb16760084592850902760d6c288847708f62d1421d841f0cca2a8c105867e80430d6c39e8b230996015c0108b451d26366c6d2402180ae1cf4591835b09e6132c28287070cbe19bc0b2877304d6356401040bb8176121c58840bb966202ec33b850d164a01ac59a84f30e7a2c8c012835f0e0e12942828b410232374474c41198e7a2c8c34a868f0e821d0c68787770eae308c0de85b30b6a161c59f40bb80d62cd42438b1106be1cf45918025168a13cc2658511061204c4347869101762c940be8d8d18462ea40a485b304d604646d486d9167e1c0c38486210c36343c2518aaf0aa21d5a0bec35f009637220a4c06b166a0d7c39e8b23004a13cc265869102fa065c31381491d32356c6ab41978db218845154149837a14445d4865f06be1cf4591802509e6132c18481310d1e189c30e8e990e821d0c687876d0eee05242a88c2304822cfc2d9878482fb1a3c3488aaf0c4628a208cc73d16461a543478f6d037a102c08c8b3281771904598406b966201ac59d80bb02fa2cf41bf840d163a2c6c0cb8109162105f659881df02fa2ce41b884aa82fb2cc40358b3b01761cf459184cb02fa2c6c1478d0f0eea1be43bd8439168a169c5a0834707860d0c58b434789e21cf459184cb0a221a54347840b1752145436a85b31b062cfa1a1c73d1646132c1d283c1167e070c2b1428f8e7a2c8c01786930d1e05245228241168619ec6c241df80d62cec05d8439168a1cf4591840b081a2d0c58d8e131a2629120bec0bb00d6103459d40bb80d62cec21c8b4516622ccc25e8487162202ec1478b3d02fa0d0c58e417d82122c6c39e8b2309aa103c5a18de319ca384a05dcb2d1672121c58884bd01762c5c2438b11097a1cf45918b3309aa00cc21c8b45166205f40c98b25167a13f40ef83a5004e37ac58c85b90d8e2d020efc439168a2cc40be8b2509fa064c59e84bd166601ac59d86950d1e0ea41d38b3f03be1a642c6834709be2c745d4873e87531cf459184d500661a3c6738a911bd606f42d985590b162cfa05dcb39166611f404880bb07520f2c48a4487890e2cc225ecb3316620cdc59e836b09572c44243c19116590cde598828f83262cb2035c439168a11dc15e82c108f6111c1478b33066e2c7421f842300d62c94148827114460d9c1b48b3d0f2a2c4219bc28f08722d1419b8df316790cde39e8b23166613c433283671a9a3ac43ba428f88720a3c2878503167a0cdc2438373162200ec6aa448788720a3c2878503066e2c9426d84bd16210cde5a28b3d0cca2c942238477057a0b0423d8b1d087e0a442118271148e042c19b867e851f111c21c8b450e7a2c8c23b847b090e2cf426584ab1d261dcc2d786d7163a10fc147806b16491b5e21c848709562cc425e8b1109b62c94320c17d1659136e39e8b23168a2cf42658e930eea343c012814904821dcc2d784f1088e2cc4024810f1b9a2c6c13584110cfe0a6a25ec0691b7912ae21c8b45090e2cf433284f116620dcc1b68b111672017c68c8e9104d22d0459f8b190daa060c3b98b250b5e07dc0278162890f1a5434984db1ada342221cc50b087236ac588443988722c745988b2b021a2cea19bc4111635008628286930d221e9c32e841d066e0d6c0108b3c877b048c20a8417007e13941de832e862b0f9469c431194be2b2c4fb8abd03922b1a187c2e71d9d06063108e1a801721ec0c084470c820604223800b01da33da005c30f0302111c587830f0bd2002a187c181095612f4428861509223312005cbb9107606042238311062a11340058815118e226c164848b05ce0bfc3938cab1c36185c6ba400b977220ec0c0844709060b347af87a30f4a1c943688cc10016121c245889d13da20ba005c83b0302111c0058311061e126c1e987c1112e1b5a3e0c3d31772002c6ed885916f61f020c0c83b101222444048cc5090e227c24c849d09020f4c3e08bb9030221c2404c3851116334c44f849d07a620241648aad0f82060442f4e0587ca228a448cbb9118e120c44f88910931379e2418d6a9ba70f9424e4cd381da334a6e3c54f1c8137161768e1e9b83122c7124da387ca363e176837680a72eec0298c4e892b122c24a43138626383a63ac483139d22762458489113931ce0538e729123122c4484baf8d921a725b6c2c31b1d0d5e1ab837116d92dee22e8bae86a32dd41a88b7a8cc331cc635866118e9367e1f68c9c86a30d445c54b03960612726c7c73d03cd35fe14e8e4c9ad70b346a34d6985923bea6b2c2971cc5358e2448881889a351a3e0c88107ca1f026a9c35f16dd087617c821c9a6f14e403e485f90be0f6c3e04d2d881e048a27dc4fb1ac52ee63488bb89a5315dc7204d2785ba15e435347318bde))) (q (q (ReplayFast.packedGroup 6 0x120c38b8b4701b620f42488e7707ee0de435f400b80ae0e0432f813b0012004409c800b022219c433c867b033a01f430185e91c0600ac0e08bd7188e31246298c3309e207ba0e0c321070e1aa42ed402b897612d42568587196e00ac6248303189a16a43948c4f195a16d445c8c750fc50446005805707020a6414b8011003639ac2c7811109820be4249812109fe32cc083812f03861be46a485910382209c3eb8829104215641f2844d1605070625d84ad0b0e04e4171822d05f61c9c0e087dd0fca1f8c1f28d3a8387163c3fe881310160b8c2418d62838311d40e1824516422c7c5cb81c1180913fe4068cb31046004400d8139020e224c07b8bc917c609145f741118016015c1c08299052e0444735874300ae0e0414c858f00160a5c44682e70e820bfc65987270e5232ac65688d709fe18c42aa474380ae0e0414c8297001639ac0888009002e02943a0882d0fce231417184831d062c142a7838b11751d0602b8381053239ac2c7829705ce0bfc3938cab0e82381c414844d07091d0602b8381053239ac2c782ff0e5232b40058cb311321f747418c1b0a9e0e2c44a4111901a208c458822d0f3e32cc449400b80ae0e0414b811d023e130400587d710460c0c3948cad022239ac27fc7d710521d3427f881c822317a43018c751051002e02b83810532047c26080db027604e400585e90c06103c33886790b1e22340ce806f1df61c9c394872b195632b43788e07022203c407c88990fba31d4449400b80ae0e0414c811f098239ac2c7888d1df61c9c394872b195632b43788e0700160e0408f84c1023a13fa005c38101b612ec25a84ad027612fc09c855507ee12443a0845b0826067429d800a8e830fdc09d8009002204e4037807d0222117c0788e231d12104a2aac89910c21d343ee44ff897612b409d8009002204e427f85870a6e067403e83e908be0c845ae8d4489ff0e2c65b802b097612d42d4813b0022005c443887d0166014c60d87d4871704ec0048011027214dc0ce807d0ee2117c1908b5c87030e2c076838b027e04e41c082d90c22099a1c8c6690f260c0a1c0c3910702155441487e5104a1cac365838b117e13fc09f813905ae099c2f486690c461304462455587220e2c09f813906061ca465682d704ce17a47af8483003913fe22383910716002409f8139002e007416b87e104ce02942f4861109fe16fc010849107ee353c20a44ff888e0c846658e7719ae13fc170851b89060f8a27fc8bf08a22262260c69105f2335a1c8c38b0702206c41f8847001204f4008813f0272005c22a82d701da099c308884b0906157c426869105f2101a1c5c3810536015a1c0c05705260e0417887ff108e12b425f854d109618542f78c508703015c1c0838b072111d63a18c4a8723015c14983911105070e5e78b9303862f521c8c2f1095a04f425f813f02722cb460482c50a9a047c30a8bd718a209143a088131806205a1c5c011002e380c1408e948703015c149888305e212d4256813b027a004409f81f11c12085c09285910522185c1c086910c9e130467c813b187630543ce87031a1e04e46048475023e31445228bd687030e2c181872719560e04173888c87031ab42a68817095a04f425f813f0272185446285ef07022ca41c7c12105890e2e3f382e706060c1435643818bde1d0c27440f585ca351a02bc70d0eee15545a8813b0012004409c807d00ae14e41c58381071e1f2c07a88b480af15545a8813b0012004409c807d07220e2c1c08c25184e30046098c2b09aa13fc02b84510a36378a07acc25184e300460980f518511dde2aa8009002236fa21ac43508c11dc61f48f288ed71ac42db849a8e872e7c0e18c068e83229c40685ef115516162c287528e1b04ec0048011027232bc5a847079ee204746a2470180fa067237cc011002e3b2405946e7852e14ec34246e1897612b47478a4b05ba162235fc43b087a185c078878e8c831e943688a7a83fb123c0fe454d8d1e0b7c66b4475895a002409e8011027e005c20382c505be362215ac64106050ac62b282b10d7a11d467682b50a990ac61588cec8bfb192c2fe45a18b421afa36cc9170daf0f841ef892a8d9f0f944bf46c797ea2f640848b648d73086c7aa850c8d33160c7834677889219be1f0849c8ccf1b9c0614665889a126232ec3ff01fa10fa329c64b0c8a09fa320cd35093118761668e2e839b0b7c07581cc8bfb123c35c41e18bde2c22012c02500921dac6e641d783ae078416245f580321f122dcc0651a150f2e29a867e864b0c9405083ca8b63196429e86528b4f150c04383a28017002c367434580160d12203c00b080d06ae00581aa8b1b002c78e420b8016082a2b9c00b12e1158e0058f5289c3002c270451980161c32287c00b1dc5143600585728a07002c6d3450180163d2a27ec00b1bf1136e0058f0e8983002c79c44bd80161e5a13cc00b04f112ae0058e3a890f002c755447780163b7221cc00b1cf90ea600585f4874f002c654437f801639ea1adc00b1d0d0d1e00585fc8687002c67e4337801635ba18ec00b1acd0a3e0058d3e84ff002c260401f8016007a0efcd09095e0e8a0cbc05f1bad05f63fb87eb0fe23b443fd41498906122c36f8499053a1b8208cc48309162eba067cd6105f902ee0fb804f0a0101ae7a8872880ab16c44db40218042) (ReplayFast.packedGroup 6 0x2f9a004c017005604f409c82db03ca028c029870d05321304004800b00d61f143dd87c90fa21ee43da848107b20592004c01700560b6c09e813900a6197c0f2811d037a04ec0048011027e14dc0ce807d06962f5c6048c15189200bc265826e82cb0b244564053802e00ac09c813d05b607940b2813f01461d4c25a813b097e13045968c150e860bc4093812b05ea19545f9805318a617141388c4110461edc1ed881c82cb005c09c813d00560b6c0f280a3001601ac2a687c50f961eec3e483d908aa12743ae8cab038504fe00b84bb095a0b6c0518584804b11546a3401b8b9a390200bc017044a006c37c8886803720dc2fa80170036088418182cd09061ca4656807f10fa15643d987e707ca22b200dc01705ea17d4348874306061ca465687db183621f200bc0250036101c37c8017103620b441487e9104e350439388231956370200bc6f9080e009425d84b50b5217d40b28017027e1fe44628b61117104fe33c8483059a3a0c1f183010bd21c9c655888d09160e1446b8e0f115a1ac422386170b6e1a0c45a4017804a101c37c85f502ca19e400b819306061c9c3948cab195a05f41668e83048a153c2f481c11176393409f886c83830b34241848b070a235c70788ad0d62111c30b85b70cfe22d20b2c407004a21340b288450f721fac176848306ed05f63fc88c51b8222e20b2c6f9109504fe0518700804b005c16d84c08037005c1788743097612d420382db0eee16a413581bd0df204ec09f8b251682059400d8125050e064c0c881c10049006e457801b03ee05f20b2c0210696155409d8b2504d604fc32f82970a760a1c0928b3d0036132c0278164804b2c445928555167a2d0c26384f500491dde34882f319ad1d0e16d8cd689a7120444f8494880f089c00b401b9632335a00bc8370fde1be4269887704521df43bb888710ee002409e8011002e223434882f91a96101c00d87428eef0b9418087271956122c35885910eee221a3bec011002e02ca3bbc3010e4e32ac46b8729195a120c12283850c3a22b4331854f07a6174429b85390f960f8442b474389061fbc40288830e830b940a3c5ef07c5006e008801b028d1c5e1f2835c8e0304f409c82db03d9070e17882f903861eda37cc00b0f791b8610586d5868632ca10fc0b1015e007c2b9821e807314dc11281a10072066a35fc2391ca1147e3018a4b0ae21594351867f0566147c2f3827e8d53088c66a467d890617bc3c687328cbb001c001810686c70b4c78841d78e7a075a0c0c48b0301004e1b180128b4f13bc36a45a1892219722c3c2f70b410b0e15d82c28b070efc2d342b7856e2db22bcc56f1be1155639e8b22838f0b3c0e3409985d202620fac20f03e914061728de089730b2425c44ff85a63afa161c2c30a0111d624786530d750b760d88f4e80d70b74035426d8d1e3c4a0a1c2f70589032611680c880d715e43a9400b8d1e002c16e8cd700d6002c16e813d02720bd4178887704da13fc0a181ed0a9e160c23a884d0fd621142458dc488eb01ac23a8587091637142aa848110d1161e4168ca50e5e1c9457186e1118115562458dc50aa911d603587fb0fda1fa43fa848b0902161a0a1c2f505e2049c095826d00d611d425d84b50b523904735814300a619c46184475897612d42d484bf0caa39040a18053827630545f98c5300a609c43f4426d971e002a12dc2c9062901ae00582dd0981002e0058121098209b441b854d05c2223403587b10da23b3c3ed406b8012005c00580a50242388423a400b84da002c6948011002e02cc25d84b5027608a42d580530fdd002e035800b097604ec09c854d19c60bc433e819f1cd6096c301829a8cfb3a84720426d85ea1532035c00b027601bc0c8885b0cfa00743ef880d012e1534170883f05e2049c17a8b9517322c545898ecf10461fcc136806a8cfb12041ed867d018a1b8c39687630a9a0b8417882f90d523b3c3be884c8d531f6465287d68cfb0f6c24080970a9a1f6417c87050fcd19e617382e50ff516d62e285cf043115562a682f10aaa209a1bbc3e506ed161e1f2855589361da43688ca489ff0f9443e44758fde21f46e0887687173c641068d4a87030b34784869a84af33a453b424589063d7a0e0c4ad097e0a4c14b861480af114431386688057002c3dc805703820a4c3db82e305321f2c01582570f660b2c17d872719561f1426081c39c1e1f420e0c00b0f6600ac02b84ad097e07043da87b90bd20a5c3db87c505c629ec3948cad18ea180c3e741c18c2a091414d402b80161f140e1802b05b20702015c02b00ae0a6c0e1824585e215320e1c245038600ac0058057027604fc3e7845509060e143e884c105f20b5c14d87b50e6607843d186170e4a0a4453b81050f850916015800b0f9507be24184988387002c3dc41c1827e04e45a6411189161ac2015c057052e002c3dc87b30f6e1f141718e6b0f9e120c7418b050a9e15843e4838b0f75002e02b8381001620fc01582990ffe0a5c40d822d107e12d409d801102720704088811f0982213424582eb168e20f424883f70d7e3a2c20941119036004400d8139196620f408380f7089a04420e0c13b0012004409c867d08be1c02088cbcd17fa09145f2402b85321ffc14b881b045a04ec0048011027217a433886790cf6380c0ce884d00fa122c17586031096)) (q (ReplayFast.packedGroup 6 0xb34241868b0a6206f44de8ab1152a0b946a081a707c63a0c393872f0bd2153c39285c308da1c7c11586e10d220be41908767093e36741c745c383de111c2b3453187c20f6c4bd8ab1152a13ae2bd80a30ecd11ee493848308f613ac764889f0df113ae7808483137a0b946a083e31d061cbc2f4854f0e4a2ac424e844708a62a541f4856688f711ec1668483115a3b24570447b859a120c4bd847b115a2b8223dc48304be26f41728d4107c63a0c39785e90a9e1c9456e849d04de114c2948a95064e053c27540d1924e1b5456f8a6901a22b6c184c4830611034656f8a6915b611d4570847b12f60bd416d869103620b14493825f0a62170c55881dd01a2124c56e8e050606111c229872d03a62a54366827f0ed602b478c45c39df22ac2298c2cd0906155c3b7861d0b222b741718f190c7a28e223dc97b15b611ec55880a3137a249c24182e507c63a0c2f4854f1c8e381423c844708a6104c1908a9488f711ec241855708ea187417289cc88f70b34241855704be32c430e859105ca0b8c78c89cb0c7a268a0abc2e91969038e11181b105b60bd42e1876502ae05f410d86b901c61ad411a847b0a611dde0518e428ed70c842c883430b7a3bbc5ae854f023a391a3aac5911ae507fe17281a703fd1d4e1ed8ab08e8733a4571470d86421184491470788aa19f22d8c7650b611c0616886728df3126c370c48b15c11436286869a8dab0f9456d46c988aa120c08346c183820daa34cc09119c5034e1738ca71c49019e0698066820f1b24399406780ce041a341cd350e91198e1668e11060a3bea320c1b104421a6231ac0e51ee111d623a87488693142c1a445f78c162e6a295c52b0bb516de01786a0869333e41a480651a95101e525845b080e15c42b2858d8c7e18d40154585836e0dda2b1cc7d1b590ac62cc82b08ab33c641fb84930b1a352a26cc6630d35135e248813f025d05460a8887888e3190403f43cb998e03221b1c09d0142007a150c4d909ae1a820a8c151054239bc4444151910a11540a84329820604fc0298328861b352c2708065011609fc05943098ab20d8a150c2a1111e054422a830911090a961668483054a0912185c33b00a50c260a8844d06110aa62f7838085430a840a8844d10e50a860a8844708a6115415042a386761382150c48b09061a2c186830b0546126c3ae875f0ed211c465686d105520a8434d85e907ee105c076856317361614245848309361d74185830d0d1611c41e583ed166d16164088a7b10910f2e245848309361d74655830b061a1a2c23882a90d5e185c150875f195a1a6c2f483ca8ac7200453d883085470fdc1e987bf0ac6221442783db10ba16dc19087070bee181c14f851882a3161443c82a302a117d61fb85f485470e1441c415182a221cc444858510f220e415186830f7e158c1f08139109d1a0e1e3849d0ed21b445de88068547217424082a28c07160c72042a389160a8a1e3c3f70c06184467780ed0fc20f1c20c45fd8b3a17f233dc3a10cf30e7c329c3a90b9b123c1fb82f9027e3c64097858d81f2111422c8e008b0b05442c2858d0b9a2222301c3f70c2203b42fac459082d17360b6888e8b1b163443945a985c6351a2c6c88f0f7e20e42c685a90e521cbc6568725048a12742f483db07c216de42e8b9b109d16a6166848f1df60bfc17086bb0c9e207a2c6c8b3115221043e3801d101e17bc18188a90e561b2c35b86688b0b05444478309843a21ca073c3ff01fa039a155c68f07ee180c699845b15f9054643c830902a220e212bc48304ae1cca0a8c5a90b6e120c07b82ab11120b7c747858502a20b9c3e6886b102229ec694872f116e1c946e9458582da16142c6886f1a5222f41f2825e8b6f1224151458d85be05b42c642ab810a1aac41542a389321da4368830d06160a8c36082a905420bfa151c2ab05460bfa2d4c4891072120415a458d9d1e230a2c2c16d0fa50c2618488388ae717a45d8456387ca21fa184c87906120c3424484291dc21d522a6c5e91cd5147e33d86a28a330e7c01544b981ee12e2194c3291ced0546173830d0612123431081511c4d07ce11981f28a1f1c9c17f450d8bd21a742a7856689fb17a45cd44e18922388a26dc227029e14b40d144d58bd232b412244c784fe04ba260c45514dd12fe1f08a9c84bf115445140858fc203b411982d7052603a412f873d1dfa021425f83770f4112fe119829301d2046c00f44bd852638d225dc1dd0745033e173868d034e0b2c067436b83620acc11c81e70d5200f400f435f86be321c1a98c9286bf0dac1af8c7a896b014c20c44ad8a6a0fa41cd44ab8442382224ac4831c2e383a00bc033002d121e240849488ef0b2c4564271984209c45ff44758e5e1c943938cab05ce122c241876b1d05002600486e08873002436a421f8012087a203c0090a3d0f76004847487530024329434580120d121d3c00907b906ae00481aa86ff00242c6420b8012082a1bbc0090ae50d6e0048562868f0024270434380121462147c0090a1d09fe004850c84df002427e41f78012136a0e1c0090979070600484aa82fb00242434165801211da09fc009087104f600483a8827700241d3413980120dfa085c00906b501ae004834680a700241a1402f80120a3a015c00904fd007e004801e802f37fc26a8de88023153c695400b8216) (ReplayFast.packedGroup 6 0x178c3f0809b027e007c05a8459004211fc1f585e107462f7c5fd84b7095e195473c805f02122e0a05ac3f705462662017c0b5032e00bc273844708b611641ad849d0ebe1da465686d106060cba1adc3e1153d0cbe4f48a891caa2a2a06cc3db157502d619780b501b212441fb81d308b2008423f835b023a026c1d184b7094e185466e435b87ee124405a8459004211fc2f083eb03a60364197819705b62ecc09180e5081a32041ad8105115e082c160808b191a014c1d180590a862e0c64e8353075e2a4a1adc4590bc20fac14d8c60865f116c05a415b8536319a05ac0d9016a0fdc1ad80f902b6047471e841482b7036405a835b09c203e428581d307ee124416d812301ca082c16088af0536195453e84a90826056c197435b83a60fdc24882db020a03f40818127024a04fc1af829b066e026c21d808f08fa0b1411f8dfd0962104c684815b86f2056a105c2f5098d02d606c819709220fdc0e98e8105c218fc1ad835f09c212fc05a857f023a105420b84e51bda1d6c1058e7f0ba115fe16d856d844e07aa05ac1d307da02d408e8415082e1394197867106f21b1c095c3e515dd02d61f682db024607b40f58e4b0e7a0b140958abb07b6062405a44bf89220aec0d882c1025d0d7e16d80fd0206049c092813f032a0cdc04d86fa86b70fdc1ad8b4a85c30fdc74081d309220b6c6cc85a10876040c0938125027e0cdc170809b011e37f472740d986be15fc347849105b60fdc0e9845b08b211fc73583eb081e17ec091809b074612bc0da85e1097e007c0ef80d904721d6225fc49105b612fc2228a7d04fa22bc02c86c6897f017c03288af05361b1a1afc2db1c8215b42bf80f909c2142c0d5435198aa2dac1a98c5a86730d7c1a842e18ef219fa0cbc1971d6a0774051849107ee074c072823d09ce111c22d8459004211fc1d080530b1a185c218833905c20b9c176812f04fe26c44d98995029317bc0a4433989160ce435784830f5e1c9425f849c8b1b1244051844500be1632273c49107ee15e405181d303ba039411e8eb505b603e4270850b087a1d4c6c48a7d0b02139c457827f1d711d4e2858b9b1a1238342c6c065115e0a6c0ad40b597062f1405a8bb28af339fc2bc443d87ee082c2c6832b082508f60818125027e0cdc69e402f99a21a3c0ee849107ee074c207847f07420e7c09f8053005e0cfc2704197832e12042418ab90afe065c240848315720fdc24882db087a12443c7812f115e0fdc347847f032e120416d8e6b053608f453e84af0a160e8c270809b1a5908f615c81d307ee124416d80f9088a116420783eb047a048c06c809b003e017c363423d87c22a320cbc1d307ee124416d823d020a03f40818127024a04fc19b809b011e11f405682c5047e37f4258819708b610ec2098ded0cfd17861f083db1519065e14d83f70bc210ec209819702b5178622c8d5502b515fe07e810503a6040c19b812705b6049409f809b011e11f41bac2c51bfa39aa19cc3f70922138422284470c2e1b7a11ec491047a04bc17083f709160ce422d843f0c2e1abc3d78cab0e4a121c3a98a5c8673124411e812f05c222bc245837507ee0ce421f861711ae32ac3a9443d88b634cc21f857f0ada16321bac73109361d74655876e8673122c22384990eba1da465586d10ed508f609583f7091612443c7823d05821384222843d088e185c4f0849914b21d7c4d98cad0e66116c4d842c187ee0b6c03280b3011611fc349873d004235e422c833903822d2a11ec1d307ee124416d81b1016202bc13f8053047a0364160823908fe0ffc25384af0bc2116c21c84e1087e10541de85e90c2e19c40cb83750f261cc4363479391ae1eac3d78cad0e4a3d7c2438ab88bc30fdc160847f00a619542f084450bea077a3c7c3f709221a3c23f808b074615b47204785813e04fa06bc1b10442035a21ec4450f0a10f21ffc491015e0ffc13f478d806e338a3c2c4470c2e31123bec01507ff0ffc70540d785b6035a3b7ca6f1c1e28523b6c2c91a711dae3b58a031ad228fa3b5c2e714f6383c4ed4633813618ca3a9c7270eba29ec24389f48e9712dc25786548e630f6c52e470f87b62ada37ec10917b51be61db83ec8db70dfc7ad81b304d9175e0be85d680cf019c10a46d595b2034436d8d290da91b6e36d8a6901a2249c3a98e6f113e121c24e8455157d1b6e53480d1124e05b456183db04be39bc5804633813e007a300cd491c06180431946d58daa1b6a34cc0530d311b5653489270daa1be412f8adc8df339bc06846338c660d1a31ac3fb0c691b866a582a79ef60dda0e5c2cb07ca120404b855b054e3b5c23583b30e961b4438781ca854f0b2c3af87690e161b440e5c1cb054e3b3a0e5c0970ab6072a36dc019124d1b1653c86ff142d1b0e06d87308a6314c46c846b98906126c674874c8d6b1a4c68f455383620884783425385b6028c0ee82c504a607b2298c77b0a6105460a885528b870544362400182a20002298c1510db513fe0a8876c8947054425144ad82a21b0a24fc1b306ed11ee0d384fe88db0c8422f84ac871f117c2b340d181a22b620e3cf0303fd01fe656868b00fe357c23481c681a32b7c241892714d2034423d83d307b60f841c78ab1152a3b24570848b05ce1d2437e8e830e5e17a42a787250b850b7611182dc871f249c1f083db07a6))))) (q (q (q (ReplayFast.packedGroup 6 0x151c01784dd1219160648886b9119d155e348849107ee11fc3f08dfb1a91151e52e84810b02101c240802f02da24342a384c10aae31cc457458182da26b45368d8f14e515e65418d8f151115be16c860f0d4d0c1670783050adb0b2c3cd431388aa122c18944d18ad2134424387690da2097c652895e89a3097c4bb44bf897e134423b851d1e02097c58644d189a222942b4c25f1321157e49588e30b2624c22abca5d012e259226eca7109ba26b22a3ca6f14e62854260855e8a3b097c56a44e384be2ada1f8c3f108ee097c57943f1930a256c4c0862307e1137652e8e5312c912fe2418481097d136e12f8af089a3097c4c744bf84be2b4a25dc8ad126112c60088d72892b2bd44c28f01157511166fd8f18806b00d468844418862147221ec37f19c501060ae8041007a338a218c0350f1908ee0d8823a87bb11646cc414f829e39a40f443a98f4209fa1b9c6fd17f10d9e296802a847705c4162823b02e61b021afc69117d90d4e1fb84148343123c53a403787ee00dc02d807c8077142c53e4037807600dc20a405b80b6017c71140ff81fe1afa00ac3530339001e00a80071d7a135a02cc06300b206821a9ccf31af611021a8c0591ba90d160f584e303c9023e00f8633011d0ce61b9836716dd0ae622a8a8885470f8452b423f87ca29b20fec48f1cbd077e17182e511b905ee1fb843b00d236620a4c3f708b63a020a2c45b0c7e10f20a1c431057102d649583d9123d011634881b1028500be01780b5005e07f40228e030c9e123c17c8149171e1a441fb847f03a6077c11f829b08b234440a2857909b60ea20a2c2db028a094c1f581b10446085c2ea817b03cd01160178045016b3be43f082a3016901161fb81d300890b8629c82270bb50a8e24786911c0635242178e6883fb07f422d863b091e0fdc21d80690d2211fc2f181d30546014c04581de85470b6c151812285830f941f08a9885733c647008d4a84a7151c76f423f891e1a441fb847f03a6077c04581250b9a1384186864b00ca342431a82b883bf352c1af8e02828b0b6c1fb82c11d7a022c0928445049a36e41d14045891e1a440228d491c0639fc1af877d068a352a022ce030c9619146a182f90d2201140d8814504a5065e2ab85bc82b70f941ed8a6082930be42b4857507b9011617c86911a92380c6a186450c963a7c0a281b504a500be0178931005e01140a4815b078e2e3c245891f032e1cbc3928ed71255065e173819682b700bc4864149808a00bc0a481df02b6244c49c8925123a0b341ea83f708b6114c24e87690da23bec740890682b70b840ef8021029200bc16d849107ee074c22d8e8108fe056c1de861701ca03e421d8103024e0cdc68482c5096208fa170c5e302910af63418ecc83e70a540f941df805e24c40a485e307ee11740178e8102b6185c170415b921a0b9c46b87b10da2056c6608a7b11d9056e53d88f88293056c0a4802f008a22bc3c585c103be244c49c8925123a241c1ea84d082b7052401780450b8222bc0ad82bb88aa24b205ac0e701da1f8415180b50c65056e22c81df122624e4483815b01da0e042f485f483bf122c24c87690da2077c48789351982240a0efc55f11fa1d2448241498292019402283f709220ae4010847f0116077a15cc49100ca04940e9845905823664057820b00a6039c11ece771b0e17d20cbca7b11e9052611e8447032e008401780450b820fdc15c82bb02920a8c30b8dc282930af46228911121e052447742bd922624e449b81e111f50aee0e983f70042011401782db02460394206849104fe11fc0458e61074601640da85430ada0d4a15cc3f701da1f8404d82a309220214222847f0e9612ea11ec12509c107b61198290808b3ad402241db89b600aa0a2c5810ade00aa022c04503ba028c01782db092222bc0ed8ef907ee074c0728579047a04bc15c82bb057a34f423f8053067e0cec0f6845b028907b614d84950f16319c3c58431081e179c0f6802b09ba198449a8385126d076e0ee80a30672116c02288af005e3be414d83510f16319c010849103ba028c16d8615001a000c201840d09ae0aec0f68ebb1ce20fbc36c81db188107b60f6857b0df21b64630435183ba028c22c833983a6039411e84e0808b3ad477c804508b6124409281450c7e36620a2c49107ee0b842bc843c808b011477c806503ba0494248814500421854684850b01f10516248806503ba0b6c22c81d301ca2e6c07c820b1b12177c2c081451af10116092865501463be40ee8125008a13842488197004200bc30a84911cf21e2c02c80b107ee13842bc840d06a615ec1e883d3093a1da4368864906a20ce426e84be86a30a6c1a844959226244448788fd092a23ba324c90911e22ef448e44bf8ca219246b643538db20fbc6468b8319020d4c25f465588b61382022c491032e00840ee8125008a138430ac4030b1b0e840294197824a1632022c1dd005e06f430a865500b201840228197081a138232ac2270eed065e36c83ef191a2e0c6408353032d1856030858d88b213820cbcc0f17061bdc640402f805e3be40cb43cf873e0f3a2bfc60519a1139e333849c89cb0f941ed8ab4898f2f1464f8c8d09ee307a25fc5ad00aa327a254c73d0db90ebe64580131aa631da197c2e705da2822151c09b0f09065e01780e709220fdc0e9808501da) (q (ReplayFast.packedGroup 6 0xbfc3948cad0e4e32ac15d848b11ae1ac430b859100d617a41228ab882ab052401ec15502da06840aa8025017e00f4017821103960f1c0a841cb9bb61c9c6558e0f1459055605f81a102aa02d412f4155834211540aa8025017e124415d85870c2e247c12f83910bc217a455c867d086627d20d0c025156d0556012802f034202fa01ec491005e02fc01282bb115e04140e58155042207b40fe803d02a107b645780b1015e029c0f6421181b214720fec2e71bb60df43938cab11ae185c48f83dd0bc107b6490870f0d321b920e5c02f017e00946a181a18342072c49280d9097d072e22a8385157106864908ad312ee2b543878171890611da0a8c2cb0592252a05fc02514b901ae24882f507ee116c659843b082616840bd80eb1bda10e413f8685036e3962012c02500d602fc05a406b804a0aec733815100d605c40d081cb04be2baa0d0c25f125905c60b8806a82ab049416f869105ea193c0d0838b0b46084410983ff0d6a10c41a382a102a905c6017825f130101ae012816d02a20fb4017858b02e201ac04b8c9d08d6156c5424171805e25b46bb896882ab05540ce4151804a02fe0fe82ba80d718543a1890e804b02fc05a80bf01b201ac05f85d505961204012815102e20b2c1ed89011df61ca4656874d080e179a0b8c3db12590546240802507b6041449683d50c86117407c40bf80d605440b881ed049607b416580be8497072c57741ed805e26120b8c06b09021c120a8c06b005e12040f681511cde0fc20a8c24b02a201ac01782bb115e041405381710ad2025c372424b83da101c125848100d6054423b802f09a1092e240806b02a211dc24387690da22ef40f6802f057600f44a641ed82a201ac01784d309290546035802f0902054412581ed11b2241c16582e306fa101c49b41ed8916126c3b486d1177a0c3c0f68f591195092e15d806b02a200bc2408105007a05c410b88ad04be24da10bc2cb0592232a0a8c02f050602fe24084ba80d701ac05a806b017e1a3c01784911cd6390426f85890a86345205fc06b005e162c05f8151012e11ac542855b1b3d0546489848b0a8d02fe017858b12d23c344b6406b8b2601ac20380bf06fe122c35c8a70817f00bc4b2406b80d616cc01782bb05ea120410b864902a228845448913057212743af87630ec21c5439086e30de21b2c04b868f09220fdc1e3847f13d20e74167822d07660ec42a786a10bd2092c3368669017e18943358d3082a31204017806b0576085c324848b09361d7c3b087690e2a1c84365848104a6025c347802f09220fdc1e3847f05360e741d9854f0d4217a430685fb008205f42718455062619b433488190a22187c30c82251e86068c0a884311b7d138e3468a1d13ca0bac11282cf045a09240df8b270e45094e487831311f9085e017821704a60dfe5458913012e11aa129c02f0902122c24d86b90ebe32b42718313150d085e4b784810916126c3af8cad09c60c4c4b541ed919a0c4c46a406b8cc201ac32a41718c863592035c2bb0d1e22bc057849105ea08940b38d1504a6085c1d1403d85be22bc05880af020a124417a80e7046605c421e837f03da082c39b803d0ca201ac1334661891629ca32ac02f0a8e120424d87630dc622bc0538f0b12c9009624582e7004919264b7896b0626255a2cfc2250b3e372a31fc05319c518564d389108a43167c29042178372085a307ce4118fa160225eca6d14e21c044f041718d1e0b7c1778233058a06dc39b817302e201ac1bf84bc8beb0b2c4c945e787b624ba2eac3db005e2342235c48108d517362298aae86e70dcc5b544e589ca0e8a2dec54b03750f561ea83db122d148629085d889cb152c16244a985960b344bc443381da17d2047c337011d0ef623c83bc85830b0436c41438866050a05ac4e50169097612e84a889b700bc36a437986f235c2255c1b109550f6617282e313410aee15d83d909b6178448f4561890615822abc2b10b0112c6258847087b30aec1ec855708ba16f426d89b91572247c17284831a8213941f187270a6a08742f48cab15763d7446b45578b7a155c55b8ab918062aea2abc5bd156e26e455c82e50906051c2ab89f48ac30b3401243d98576136c2b083d881b303644984561923e101c27243d9857600bc24885bd156e26e44b982e51d9e1c9c655816d15760c1446b8459145a185c1ec42bb8576136c1ed85bd005e238c497856111a10f660828d988577136c1ec83db0576101c49542bb8902136c1ed85bd005e238c46882bb05ca0b2c6a3848b02da24c22dec4db0b271cc4486458185b201ac3514547805e151a2b0c2e50b25151e2c0890a89c7287c3a6895688d71ae43a6856108d61d1a26ec07509cd136e2a384dd09b6138c55d88a51571138e26d84dd043a138a26dc54709ba00bc26d85bd127e271c4e2848b0d7116f624085cd0b7a126c24584951261173657a84771305136e01784dd0a8e136c49f89c51e02238a26dc02f09ba151c17284db059a0df410e89811ca624b22dec7690da2350226dc21d09b5164e2b08e8286fb11541be454782da137401785471372164c24589730596138c06984071569164e737851c8a8f00bc0b684dd0902151c49f8477138d151e240802f02da137417285470916126c3b486d10ada29ec4a6825f1eb226022a3c9851262025c6e3850089bb) (ReplayFast.packedGroup 6 0x3a6226848b05d618c40fe84650dbd035e06c80d70d1e0b7c0748151036605da0a8c0d90022098c0e88151089a381448f415193f22ef43978725016a3b1a074c26301ae004406c82df0d1e390473585e905e203a41198efd0a8a183c2c0869f032e076424f825119c61b6c0ba8aa481d31134074815102aa072470288f282ab38144904151959a07244fc40e9889a298c485862102b6091a06bc01101b2009406b8483159e2b0422684c31c0a170206bc01101b20094068806b0eba32ac70380d7147a28d423a8a1281af004403587690da203a4008806b0eba32ac226875f195a05446e08c1b08ea258c4d580850022277c12b80d714c505462458a61159e0b9c6b540e98606299206cc01101d205442418ad71cde2b54533802515860c0c397872501b23862074c1551cde0554008802502a21b5422680e903021aac10881c91d8603dc4ec421193f62d1c519418188ca118c50981a1158903a60aa8011004a1b542268211049618840c080e90f59092e04289fb12422ef439787250e1e3b1a108c44d0022298c31082110f221c942c98e1882ab0544241815483fb381c07b81fc82ab004455c4151804a00440a88ac300d61da4368830314cd054612e801102aa05447ac8263089a31143108631049628ca0a8c15505ce122c0088b8f02a222041314155804a1b5403587610d9639bc00880250daa11340aa8a6284bb004401281d104ba072c561425d83a20044012825d04da1b542268c450c620af471b8a3484db0b9c008826300d61da43688bbd1a3627f2131c0250da90976173848b04ba113462286211ad62b4a12ecac1007a2afa0e8c01114b9041e22a8106835b35242cc8ec91c060be434885df0bca349c16281bb1e3e07420acc2d505e20a541198e3504c609846dc815904ba05940d641cf8ada2582035c4890cc90046008816d00d6073c01280d084a70be40338d4a829f0b9453d406b80221204012890d07b6053c36a8489089a125c3af8cad02da01aa0e8c20f1a95065e0028003013e10f20a7c14f02da00420a7c011121a120426d844d07b6122424b875d0e321d3c0e8814f089a122424083db092e1d8c3668f0314e2065c536414f89260be43488ec904de352425284a70aea364c62e86171ec6094c4ce80f708560fcc113814e84a7285413980f705d232d44f041d1921a00440e88e031a92141401282db04a63dd432c8e9f0bca0112129c4db0912021425e41d19d92136c136825314e23b242d9848109b611341ed8489092e1d8436586f10eba1d3c38c81d11362267407b80570c4e09dc191842d0cd617b433a41d18902136c22683db0912125c3b086cb0eba1c6453782db142a03b40a580f700ae189c17485e903a209d2129c481089a0f6c24484970eba1c641298a871366279c0ab8a1e84db021453884db04a729bc12b89e082af03dc3138156849708cc149873a8477036c07580e5022603c410541ed85aa38fa008c011004a07b436a83db0447227c76341ed804a07b400841b985be38242cf81b90355084e172856d14f625520f6c927039f12040e5c489089a0ad20d9c23305e209b40d982d51b72072a0e0c45f00de0e620bbc60502ee32f20d6c49f1bbd02a60a582991dd500460088a72810306b4054808082ef3bf414a85451a0e3bc20aac5731cd503a673586cb1dd9038e119829301d20ddc6c0401182aa00440718e6f02ed00e614b822502ce00e410f8e090b0a210a071c0250daa0554008817714de0b7c24387610d9611340714177890e1d7c656806a82ab004401286d51cea120422684990ebe32b430a81551cde243a0aac481089a12643af8cad0c2a0b7c3b086cb01c718840bb86688023009436a890d090e1d746558e07142a009473a80e3002224340aa89ad01af035c10f84aa82ab12046d18a6c8023009436a890d090e1d746558e07142a0044047c2db052a08cc292815905e236e40b28ddf020203ec19b8efd08fa04940474011804a1b5448684870eba32ac7038a1505b60bc400881b10446055435a8575038205f40e74011935a278401286d5121a1134240848714b2185c176875f195a2e3c53882d10d3617a429b822703da0fac0084155844606c417882db0d520adc04d823b058a0854058836a81c7009448684870eba1d7c6558cad01c6055435586d51c0e120422680851436068450f8d7f0dbd055607180250daa2434243875d1956381c3b086cb07b6113424082131cd617a40aa825303620bc4136823903a609fc2554155889a2ec40aa421381c6009436a890d090e1d746558e070ebe32b41ed84811cea084c12583171c4e164414e8cdf143619cc50f424b950627945ad8a868427055437a8213132905562bc89b081c7009436a844d09020554071808503420cbc36f4155921a05541258e6a84a706843348a1c849717a401286d5090e1d84365844d176229ba109c6f504ae26ca0aac02502aa1b52108c54d0cd107f6318878083db117c373414d83d607a415f81b3029a0ddc14541cb852a18140ac826302ca0ddc6f741a18dfe188450e4155889a29bc53889e10c4219f205fc5c71c8101ae538874d12c900463ae875f195632b435880110d3900f616682e7070a1d242878729195632b426c88d6804b0aec01e8e67007a39bc01280bf02aa01ac17382e3146d01ae0128abb017e009401e802f0952))) (q (ReplayFast.packedGroup 6 0x120c01e83010a3624c439785e909261c9453b86d5027e0092025c02901a6136c244802f05ca012c24182cd1a760c546a383db15fe112c2df84eb156d034e17280d301a212240258483059a34ec741851b1a8e0f4c1ed854f0bd2111c22585bf0ace2ada025c08515e2012c52040d385ca009424880d30a3605562f4813f87ee03b43f08f73004236ea069c15505ca009429780e709220fdc07687e11ee602741b18021027e34546dd839f0bfe184c015833f1cf2192c0698b0d06b60df20aac15502b33be4000415582aa034400082e5010a056424182cd1a8234ec1c2872907a6111c2df8cad0a19056676880e914a10556012849105ca0fdc07680850fc23dcc0108dbb0bd2146c5788a41060a260a0a0c6370d65034e16685f48153182c05440298282034c0148f5911b500a60698141005200047ac8eb505ca085c1808727195637040b688fa81a7034c0a08f59132d034e0a080011d6a00a41f281411eb2034c0aa86d51d8e1da4368816d0425055610e8a0681a70f942458dc501a6153c1638d32828300a40aa8483028205e446d81a51192136c128806b11ba1d7c26a8158834b120c5828c1b03be1e8c0f9872500d603420bcc48305ca3504582872f0e4a01ac26d88d0828300a40a081790052055424182cd07ca22b4184894312761a4417c849305ae178c0688251127a0a547654179805205541f2830905ca34ec26d8179129905565028029000216cc0d288e9036624e40e284db02aa11344828ca501ee1cac0ee86f1197d071600082e505060c0439787250bc6034476383df038906ce24580d31df20a0a0d2c02907ca227c76381798bc61b520a0c4db026311347024029826200a41788141039e24cc47b88e50d1e0a5411982d90c0a06cc35388d30a9e0b2c2b68e9d1dc90506098802903fa00041368a010d1e0bc414a823303e60b64302857f19de1b5477e82610452153c2be856b089a06946ee81bb011205040b28d1d02f21a941e9849d0ebe1c2c2a0897e84db04c401481fd1c6e283a0fec0011a5202145024029826200a40e789331eb223da0e7c113125d0716524891a805304c40148a011eb22bb2014c02900020714694899a838b3d644e241139a520002014c001005234a45024029838a227c22684891eb201ac12e8465039e32940fe80f70e561bc41368113005209ba136ca49155d073e5248a28838b3d6436a84db038a1da43688ca5039d071612e8f590bee2a72098c131038a38dc4cb42638a7e14c2098c1c505ca3c1400083a509061a5c32f8d410a363a0c39387290e5e32ac385872500d604c406881f3140d07160e2821d0d2e03440e5c4830395095e14c828e838b00041d289a9038a095c16684830d2e197c74182ff0e4e1ca43978cab0e1632b4392824500d6034452181311d9a114c2fb899e838b071412b425d88a619ba0e2c69709063304397872500d604d62f180d082631334166848309161ac446b8ecd0936165c2ca85dd08a617cc3c38789095a1dec3748135026604c45e183e71cae02dc0e2425793b6095c17182cd09063a0c77d83810e4e1cbc6558725090601ac26d899705c62534266865f0aa2281c24586b111ae165c2ee85f30f0e200c25642578d2e0874068825189120b8c166848311010026247845b1a4a18ec2d2817b0011092e326864702160842123c22d059e1ca412387151af9091e34587270e521c7c6568d0484230f441e6832b0a3101fe03f872883df07bc101c20306720602101c36106da0dbc5b941ef93c62df20e8c1ef15422be209dc41f084a044a039c13b05b235240e8859d00e507de24882aa83df113c2288aa683b3332453d404185be391402041d18bfa155a014c0db005106b61738202826f04d409b871e832f1af435d8db30a0a3a7c32c842f1cfd05de0bb8340819f08b4067418198fe32541b48b7e82ef16e42838d030431056e16d804482a3074c02980819c52007a039ce03035a1962025c62701ee11342448ca501b21c9c2328cb8800305dc35580111572004406b818102ee0094068844d02a203dc241806b0ebe32b43b086f10ed21b44660890b0002298c14c8115022619ac03780db14aa00a429d826f02b6052c757819f04423d8a000c44d090601ac3b086f10ed21b4466088330d961d743a7871901ee122412086271b5e10ac216832304ee045423783f5009613d403987e101c2024437585af000202040b14151889a122451a8a1303de0b343b486d10f362684764815082ef05dc0b680d682ef009436a844d0912060406b801102ee065c4ec89fd13be120c16685a8832f1b542268489032e03dc0e882c905c635a46a3872708ca1d3c35b842a83a31b54226848914ca130c48582d100d61d743af87610e9e32b4378869b022a19ac08985e900de295406d853b08be106c20b832707e609bc214833107da21520cbca35142623fc24182d11c0a351c5188ec907b1060604280d702da035c78281778022009436a8177089a12240c08ab90912120c06c418195a6227c0f7417793be298c12b8a6482770ac46a48e030b3a191c0fb813b0add05d61588d491c0607dc2ce85710b6d056e5308c1b12c5055631e8f190a26142411982f30d220d3a06cc4550569035e06b8011004a2b0c53380d915a21134702892481af036406b8011004a1b5422680e902a328c45098e0511fd) (q (ReplayFast.packedGroup 6 0x127202fc53507d211b4190845f0c6a0e4c02f83631a8a16343a841779c8e39c422f8b5c82d714a40688a71090628540b582e9135905ae07b844d091232d438e87250de6125c08a83d303820a8a0b4c4b91481058e15989c882a70d24701414b85ca379a06ac2e501a904d653d8cbb1ca903d6228813481df0b246be40ed888e080a074c7130345039e4f7871713e1038e1d68c4281c30f2c77d40d58912112c6a340c789122444484848308921262039c0170b1e25444a98483062901b616f8e410ad606aa034c2b30245019e1a18d4880af105c20d83fb065a082a024c3e90a19011e02588f4808b2fac61e8421186900f600b858f01e900c62b68e9d0079009e2e78e40804b0f9457540239d621c0a00bc027048200a411280170532090401480170c1603bc0128017048200a401382f505ae1e6401182bf0ec9009e000801714920fbc160829918c100960e2827e802f09040148017044a009400040238b3e0b5c01182150436166c18e8613051d00960428025083a090401480171d92195c16b82f5046e00c4010817704260494033859f0a06042c309852d004d00c61f48521021601cc2eb402782a61c6a011c2bf01d20b0a00bc001048200a400b80b10fc207141b14017800200c4012841d048200a417a80171a92380c10385a505ae16c200bc031004a122420e824100520bd47bd822101c6195c35587e101da08dc00b812f0f4211cc1b1816900463dc42df82c1194608cc1388959144e0d74514402385ea04bc239846100da0c841bd833d083236843098ce10586293200bc025089a009420e803105ae09040148f7b01c6011c32b80ed0fc2009c5c48bc719462f841198023002e326416080b90c6a3bfc022401787de0f0c31a8c851dfe005c1cb818b1821009e012841d00620b5c12080291ef6038c02381290cae08dc07683a508c20d2c190816b00ae01241ca8cf5004d01260c9818b042e09941cf8400804f0b5c071804701da1aac11082f503e209041ca8eff00d208d406a8cf9096a1cdc2768f6d004d011e0c481910559009e1a583951dfe031c0738027030e052c070804700922ed20a5cbdd002e2f42070c02301c21bac37685af0e72058c18c8c1c81cf2e2c5ab8b8d16ea2e0c2dd8196804f31845e08c6b004e315202bc241083a11841a5832102d603c43f0848907a60ee424e847f0eba1d843b483f30e9e1bc436586d108560c0c0d08a2100ae2a2205ac3d31a8a0b02022cb8919220d5427d4031800209040148031008a14bc1d44045824a00c61208029004a107416b82190fc203b40188691092635247018d4b03fa01142d185a51e5e07d432c83a70bfe02a2018c7e1048200a410c8025083a0bd432b80310f42039c109806d06c602d41f68ca117f61094646406d82d201e40364031804a107412080290432195c11b80ed0fc20b5c17a8067006207d40d88cff029608540f3827904cd00c6120802905ea0b5c012841d0432019c39b8657046e00c420e80e7089a09141f782c11931091631a8321042e09641cb40318482009420e846106960c841d2802905ea0b5c10c80670e6e195c11b80ed01ce00c20b5c555002e2cca018c1f1048230ec6198bd7002e00c4604831902a61cd401585af02d61e7460a423386961b5c5b842199de6038a109c41d0425085e29385330055039e67a80e70431084e2df846117fe32442128ca283fb0afc119825280cf0afc03341f38922050c134850b066505e61fb835f073e05e2073c21519b6336428382c2804b090401486d501ce00920efcaef07ca24c2073c2f501ce14bc13f8f7b09ad00461d28010832f00c43a2415991a22c144974057826a36bc02b83f301b617a4054847e80970f9450040298052012c4f0413f91ea0f844f540a988f202a209ac0f70c4e10aa074c1530d1102a6386841880e70fa4295404b81d200a403982d7009602a401782f91a92380c74f8505036a16c2054c04b04520b5c24982f90d2235247018e9f0a0a15242d8853d0152065c623404b8d22124c0258135089a12245378a7102b20004241896514ee1d743af874f195a273c04287e101da17a450a8dbb0c4e03dc7a0413580960344012852f09261a443f0813f1a2a027430986788153009416b844701da3dcc1de8d1480e703a401481df00e604d424480a903db24345368a710e2e25920efc26f0c12129c25282568343068436240e9805203a20e2c1250f4103a63558a73038a178c06880e9010a28520e2c4c114e2120c24584990eba32ac042876e836711f4756418f80ea0f840624179865a0cac32940d98496380a039c2d90c0a07b43538d49031e158a025cf5900e500f61658d96805300a40258996805300a402588e28053012c014803d01b2270a0aac3e51381036622a81791c0a270201ec04b0052270c0ac803d0926271449f8f01090626e406c830309121ca436a8cad02aa091201ec9c5090600f44e3404b809623d402581b30052280c0e286d502da3b4450341c5809606cc01481c51405073e24882df0d1e073468a8a7f0cf50716012845504be38141f08a01027227aa0d9c04b11ea012c0d987690da2350450241b38052012c1728a03140a120c53b86d5004a281428d825d0bd22e6c4f5404b8d56012a0d2c48b126105e616c86111c620002069c48b1309012e014804b02b20a0c496892f05ca) (ReplayFast.packedGroup 6 0x2540148bbd0e5e1c9400080d700220974054805f136d02a60148011138a00c44e1409585ce00a4245800101ae004447480311bce239c229805f11c1024e089804880e300444d6404980aa012400080d70022136c36a822911c612440aa83f7026203dc5968c41088e115468a89ad07de3dc41d088a51736014c61889d70ce205ea02ac0110002271a024c049089a004401488e302aa12743b486d1177a26b2024c44d000200444ea89b51c0a23aa023c48b05ce096a008c055008e000406b82ed091600a40088447089a115422986d5092234a401e82c9177a1c9c3948cab195a1abc30b817b0092017c0108a9d1a2a146c1d080678bd210e2024caf11536120c024403d8982017c52b401180aa011c03382ed091600a405480110daa136c2488071177a052c01e87270e5e260c2348cab0e4a033c357825d1482185c54e810507b901c600886d50002035c538803114de017c22d8a57006e2d52008c00101ae122c0088bbd029607243978af10e4a015e02f825d153900462d980110002035c176848b106a29c424182d10062046424c891914b229bc3ae876300ae165c2ca862900be1b8c2ae8a570546128c0c78071012a024c2e1822f07ea037407980cc8153044c02ac029008e122c033810704ba00042d680d70152113436a84db045204c40f68c4f05922ef458380550e522bb45cd8cad090610da054c029008e122c03381070002035c3468499093a11a424183e5047e2bb45de868f05be3ad4394897f0152033c1788a3c820f1d743b48cab0da237045de8a6c80cf041c00080d7008e122c01480670222002424c845508a624b402f89168223044c083406780ce1da2083c001008e0bb4014855f02221ec4033c6d1177a243202bc2d105da1d743af8cab195a1ac4357869b0d3a165c2ca86290be214c2023c0ab0052015c00080d7008e03541728135029e1cbc579872500be097454f404780ae000402384db14e62bbc1848984808f02ac03380570052120c0008489008e29ca033c0010255015e08380ab0002015c57a800101ae1b540148af70272261c1ad849d0ed21b440a78a7280af041c00080ab15ea000406b802905be15dc57b80d505ca053c03387270e521cbc23384690e321c94763835b15e613ac3b88157130a015c52141078156000406b81070daa136c1148af5026312443478d15074239ac7208583076e338c67d840f00b6014a083c0ab089a000406a8e0515dd03d60008af281ab000453940ab800224c202bcf5105e2015a033c2c900020354579404785ca1db2018c4830916041a004c483125d000601880011d9200a2000c0170062280405580010926056c02386d51a4a168c3488d1507420022023c13b026200c407a80010156011c76387690da2251c77d848902b605a41ae8067128905a607a8031026204ec4a380010156011c76387690da23bec0ad806713b9056e01880f5008e097c0c4413b81560b6c0ad80010146124c0d882f70d22380c6a480ad0bca0d1c1068344826302ac000860101ea00c409888f7141a012c12f4131800203d409d8131039e1b5209dc03111e903d601889e0818f28142b08a02815700a4018c03102da02ac10e8f051c06031c36a406780ce18f46a48dd90b220d1c19581770a9e1e0a063c617039605a2055c0ab043a00c2055c49301ea02ac72f8a6c815700c40b686d50002124c09d826f18ba017c70181530c2e05ac46f88fd0156031a09dca6d01eb1b54244803102da09042d9800101ea019c48683e5027607b20bbc06702ee047420c8eef08f20fbc1e4413b85f2124c34882db03ba06c40ad81d301ca09fc37080ad07f2154c78c854f077616442098447160503d60b686d5091216cc0f6803102da1b5424480010b66077405180db121a0f94538848305a2126c50c875f0ec2153c65686f11c8e1a6c1cf85e902ee0cac20683b503863c642d58507089a325c09d8c88816b02c431f40a98d9e0b0419083d302aa0b947a8822b058a06cc05a8ddd079100c60b6803080af08ac0d940318062015c07a8e031a8600040bc8a6f0926120c34883f71a2a0e840c58459086a352c05880a90bd20e0451f417994de124c168848300021a441fb8d431a2a064c1d082ff08e205e40c587290e5e153c2238cad0e4a127434d83d30bd20f4408e8cf081eb015c01884830daa01ac3b486d1060629ba02bc0310d6e1c1a018caf1000211540188a7100ae380c6a18617148208b41718d690e4e1cac38c86cb04ea19a407885e91a9602c405780a987ee05e425a405785f2001c24780010d2234541d0825f125e0f8454e8f7308b20ca4075830c806300c470186170daa124c53884550d2224bc7028aed00ae19dc54e830308aa000436a84890d22124c701861700ae126423281870e4e1cac3a786f10d9603d411d8669148217a4323864d0152042c794405789121154000875d0ec21d3c37886cb047619a42f480a908fe0fcc1fd842b01e2015c105846107d20c92018ca710daa0b2422a8001138a24bc17280d50f3638141be846708d21c9c3948aed07a60f8438c8a9d02ae13ac52089831ea2380c30b824b0722024412180308317123c3488d1502f22d740c5841483270b941c4418b81b617a41524189802e280a07bcc41188e11641f740ab8eba08b417480f70da501c603880ab09cd061e1e983e90b7e)))) (q (q (ReplayFast.packedGroup 6 0x1ccc076417982221d34083413585a2354434e85ef090a04d208cc2270085002e615800b17a503562918366819b2e945cc8ba3174e2eb427c8baa816302c406a82ed019902c617382e5016102a66fe8df68127024c0548623023101fe17281a700fe15b2009c179075e004c1ab4179875e05e41b2834d16f105e65b9835918f105de2de847e82e70b9c72e417186ee080400f416b87f20b120b4c01d01c1057e5ac8bf7021e2f2a0adcde51845000600081d082b3000418841558002293a0a7c0010ddd052e0008940828b00044e8413f80022b2209dc001156504d60008ac682630004431412b8002269208cc0011449044e0008afa822300044a74107800227da07fc001141503e6000898a81ef00044be40f5800225d2079c00112cd03b6000898881cf000443a40e3800228ea070c0011251037600089ba81af00044df40d5800226ba069c00113fd033e0008ae4819b000454040c780022b2a05ac001161502c600089d2815700044c640a980022aa2052c001152d02560008a8e812700045534009890a0022039c5751dcd01c60be82c3043501b63498695005501ae764842680d300045734067800229aa02bc405010e029202ac4ef1d4d012e0f780ed009606041b28c8280970dc43bf404981722eda023c001051900c616d83370c660792017c485055100a616480e08033000400c402585c6008e16882fd07c611a4123401d80020072010c001145e394c4ae4017800218e2008c00115d1002616882e70961000600480170002035c008802305ba00940108029005e114c018805f027e27c40b8894880630b9c24580c6805f008400b800101ae008c004802f00be04fc451402f8042005c014802505ce122c00480c68053000406b8d29004500960008009002e281a011c0110002035c0178009002e0084011848b05ce00a40188447089a115422984db0daa1244501804700e60094073404785be0aaa018c0290042002400b804b114500a6004801711e9008e008800101ae00bc00480170046111c22684530daa27cc24880259ee618d419480eb0415008e0048017000223ec5088e050043005c4f080098002035c0088023005e008424582e7177a1c9c394872f195632b43928e1b0c2e00242418de71ebe01ac22385e90daa03e41fb810300a6105a004c02300422ef439787250012000406b80250052015c0118021177a1cbc392802904ba122c3938cab1c36185c008800101ae00bc01280310daa011c54e403183922bc2014c025125d0086008800101ae00bc00480230052120c0e586d5092200c4024805f08b6008468a8303073e1ca40a28cad02f6019c7af40498906000406b889f04ba2a7c57986c31ee500c6004800101ae008c01481cb0daa0fdc24182c9034a1b2449b805f08b6247474084530b52241a014c00115ea009600080d71a520026011800101ae0044012804909162ef4393872f19561c9470d8617005200bc004803104ba011c16088a51555011e248832907b900c65de872f0e4a1ca4656848b05ce000406b8933090600c47418f5f093624b42a785e907a60e3c16040098022000406b802f0046122c5de87271956386c30b872f0e4a0b9c0048dd304ba011c223848301f20ca454e402f815e3dea004c02f00120562024c0250002008c0148aef0156012401783f705920004702844708aa0c0c394872f0e2a1c9407a8e8100aa120c18480d30935015600080d70b9a294c116803c8053009400080d700221a3c0e682f5092234541d08e4109ae0efc05a402580461b5402a8489177a1c9c6558e1b0c2e1cbc3928ec703922d1c226800101ae00440368a3d00d200a4012406d8002035c702890100d300a449640558046088c024c00103bd00f67b9815f1735008e00080d70092008c229803c80470154008800101ae012401182d101aa00c42418697091612643af8cad0d3617a4537805f00420a8c03480d108b60fdc6598491082603ac072811d1a2a00dc13f83b5088501a602480d5004600440188a6f168e00e450a40558092008c06a80310002035c02a8453121e017c484405580460b4424180d5091612643af8cad0d3617a408c854f0022000406b804905ba00c434b8017121e233c112805501a2116c65983f70826010c08e80e280ab2d1c01c88fc8093008c16880d509061a5c245800101ae2434024844d08a6034411f849b0ebe32b434d84fd14ad012606a848b00461a5c008800101ae0b4408c854f0aa607b2011ca710002035c694890d004629c400080d7002e1a3c16f823f00921b541fb81f7092211fc14d8e410df23182024c0d5168e2852011c90d0002035c00880230daa08fc02488af014e02c405780531ee6296c22984dc8093000406b80490021008e486802314e100a6177816700523ba405080eb00d1008e06a800101ae004416f81cd14fe08fc0118d330ad605940144023889a004400080d7002e1074135806d02e6008c3d4850b00aa08cc6108d23192101567208e6b0d1e1184207834b19c60f141df84c7025a1002011c06d02e6190402081f100da13b4720826b00aa30441198c9918420f040b08023190901567208e6b00da073420e8461081e102c1a5852719c602741e2837717f6328460f8c811936188439f4049915e02c405781cd00a603fc13f4029852e087c1538e628023012402a809300e2) (q (ReplayFast.packedGroup 6 0x9400880d3091a04ec0048068801b003403a404180ee01f2019c033063d00f62318d7280632e1c0558c8e801b003423f402d816e01c408a40278bde34841814025800e0faa010c5b30006019c0678069040a05d4008400b94f60bec16680fe800f002c29c80e107d200840b48067000e009411281af07d20384005802102d214e40338007004a08940f885b304d6059c0348303004e1ca407a8111195a05f2013c30318923054780872909ea05840838cad0b5e04d43b9855d017d009600f80691e0204ea00fc0f501da044407c814b090a1d02003c1690b661a5c3478e6b004e000c2f48175000e16cc34b800302ce0894720801f0b6900860b48067004239bc0344021801639bc2c783e90cbe14e42d9868b0042004417387490e4e1ca438a8cad02f20094071829718d62cbc61880b9026e172c2e7877518e231b427784c50a7e13fc2f5823107c609241578485037e03d2012c3e900161d243938cab05ce39bc29c81ad045a034422e80250bd219fc30b81730d5a00b42318591044a228430e402587c6009424280f4805b026406b402181c23b24782821d1c06008436a8617194a12e43948cad02f1007e020819d1b2a011a003c007019e02c436a803d0021001e1788041115e04142488007084e3b5400f83f7009d002e0b4802d023a026c04f8227006201541bb80cd052e0e3400540558062197c06983e9005a047404d82db044e06f429c85b318922cb45eb8c310172037c3ba8d0f0eae30240f181d5031a174c4338d2f024e04a40b5847e8063089c0d7802d023a026c04f822706ee01ec433402d87d2015411385391892038407280eb005a007c01880e9165a2d8c4298125025a022c5f98403021a311a016cba101c201e45b1885300c201945f98c3b021a311c1c18c33018200b202ac53901760e1c1c680f3044e16cc6248bd7188e313c02a8c3281e7089c2e281e901d3063461840cd852e117c18340bb844e038405d80a710a502ee11384b3177500b6264802d0175024e0f581b5052e0594049404d8106013405940c987ae04ea060c4c909e633ac3ba8df5017f0d2c28b40bb8696373a05cc34b0941029622b80a4816f113c05240ab86b20292054c2f102e102560f985b880e7089c039409385e20532040c01901c101de03b8421083e2fc203ecbe900ee108c61c407589ca11fa038c07501490086010812a809330a40248b5e80a317e40288b4f1721012e025839b0149016e23983fb1e41015e76480e1002e007414d404d844a0132028c0b9016e2d22026cc3102d20a6a00bc0170351011e1128ce30d2e16cc00180eb01ca09fc0dc401b9cd60afc34b85b300060bc467180eb01ca34a401f8b8f1cde05b40b4868f01c2103c204804709221b540ac804d0036009c0288cf502fe004a028c287052206446db850b002501360678451173a025c0338ed10155011e105804f02ed00fe34b85b30006011c0268051007e026c0a8403f9a520134028803f0d2e16cc00182f102da196c6ae86d51cde00440678ed100cd014601f86970b66000c3478377010e39ac0948404809f11fc045812e808f34a4023804d99c610447354047971e0822009c3950026029201ec48d0c42114470a403b834e17bc22881570cda19a427886170c36128c78c87090b2207ec6c5804f1b9900a6248845907ba2e6c01d84e0800b0b3416980f280070384034808100062e3c0338015003a011c040816d02aa39bc14d80e3005200141168a7b0e5a1b8c3948715007a39ac2f480c901b6338c04880bd018201d41eb8094807b116401e809119c6036c026403d94f61cb437180bd007a01362a681d8807b01bc06d810f02122efc092815e805308b40aa8a7b0e5a1b8c39487150e4e1c6416f8e310bd200a406d8ce3012202f403a8109199e005c01e8092800701a40408b8f0005005600e80d2800b1b5400b84b8800701a40018e6f010202fc013801d008205b400d829b000a005c32b8c0b18d2317c26580b916d205fc60c804f18de02ec19a834b08823162002c0811cd61a3c2488005002a10043018ce2802b338c2488081004e39ac00d801506360d4c347813900ad005616f868f06a60ef420240058922007414d816d004e39ac00d82df014e1a3c08e8255000a111c0268411006e17ec00a85f90f4e29f4666850b016e0332026c25502da0b7c3478411053e29f400a40059cd6095400e811d09220a6c0b682df0d1e001430b801589220fdc207817b08fe10fc0298127001b02341624005814e17ec2078c65049e1e9c53e8ccd0a16016c6d88c63182e315c1a584f6800705b4001801d05be00147478016800b39bc32b829b185d000e16f8081014e01c4248801d008200140068003086203a414d851f0a6e0052006c01d00820204026800d0d1e3904694856507463452026c2df083a3a3c040829b030230040748be719e6340403e8185009a309c276834b02b630b2002c041083a0204093810301fa0014737829b030230040748cf31a0201f40c28c2709da0d2c616805102b5001602082df0d1e001421880e9053604f473584af015103a6074818080e3124434782f50b3e357407e801d05be04f4020829b030e135c21881a3054201c425b83fd08fe38841d1418785be1a3c0db8374830306640cd84311a6d020600c892a80f701e403d805306ee02020bec4850e9a) (ReplayFast.packedGroup 5 0x31746a18007186e380c2308001050230aa005c0050012352c07880850926020462e816d01ae03846a186d502a6009400d8281050a033c228806705ca002c39586f1005a045429c806f0026012408c819e8037380c00240098012019a00cc21100560d8c195886500250026002849301023174070808502da035c172800b0e5a1b8c3938711014e350c36a8009003600640ff81a70b2214fc0fc8f19026600840de80d705ca002c39586cb0e5232b439387190e2201a4067855d007605e2010c0a7000a03846a1824b02a63af40488363017a219403885391e79006600280e10102029c0048d430042054c07b8005092631746a186d5044e13ac051846104960062010c0270592006c2a7800501c202042498c5d010a05b406b80a700120b946a186d5003e04ec0a9812500620eac0108147019d00c611386d5008a0b842304027810a034a00dc00501c20204042816d01ae029c00482e500161ca4656801b0062009c0694031800a05b40344027800a124c62e8d43026a13a4076822703a613ac2bd8c3f02a6344423080010061006e0e38004803304940204005800a0042004c3d3000e01c413d4005800a033c033800501c200641788ed102d21b541fb8491020a00240378071000e14e422c83dd1f0a012c270803f064e0cec11e806d009e014a004c0e11da21b54181872d0dc61cac3788009115e029c3948cad0e4e32ac082849102d2006405e80c30122009c1ee86171c36118c069873300d21a3c16f801b04f9009e1e980e106061ca4656816905ce006406480a51a5201a40698027059a1ccc274851108c6153c3aa85d0801322bc053810509220fdc0b4800501c20bc4598804f001202f4061809107a600e406d8ce302460acc0b180cb1b0208f41a84039820a045c22380a509c201ec19d805316a50026037807108b213841858372800b00e4058804700ce00240408e6f0292001405a80f9028a044c09f82cb091a0c04393872d19561b8c35880e10a6e025c280854f0b2217441e9800700e20312002c0e1008e019c004801d000a04447808106800b019c023803901620a5c04080090a6e052436a80050cbe03dc53d872719563c0406e80c7026201fc2468b810d6215742a8862d0c5213fc3ba85a718d500e601c8080808f019c00480811cde052436a81690b1e015405a8b810c2e011a02ac081008e019c0a486d50c2e2e1400840478a6e0a5c0a086810d0e181c205840f00aa0acc11c812301420d8c04e8101008d0156178811b05120a2c0b780fb0056042c1b183ce808f39b40544009810200242bd82db0146089c03980928013019c0a486d5011e02047378537044e))) (q (q (ReplayFast.packedGroup 4 0x2cc423f8071001a048408e83bd0286006c0928e790c96191400780350011003e2c1839f009a0ee406a800f00310026064800916c9006e04382f91a96135c21a80a10889003617c83f70922002c00e800505362cc423f801b004203ac006805109ae0e84004400d8042047c04080eb01ca006c17c83f70922002c00e800505362cc423f8125012a09fc73c824d0c961914162800d0a96076c79f4021803602041fb849100160074002829b00e2048c16d8021024a025473c80231d6e2d7c2e48c37033e010c00940239cbe0202010c01d0016001414d808100a230dc5af401b8922002c01b80151a9610d470140159a2201ac040400b80ce007404085370036005400580d2802b00140a780810b66000c1668e6f1a361c9c3948715195a038c00a822d01ce004406b879f0132034430b862f0c56116c33f85e91abe0e04077802308c6121426782631ae5006e00d808100be01c41d2822503e214dc32f85b3186231245b1818d0306302460a84cb09ea14543ba877319d616bc019879d18660de461d401b810208947648537001217642ed85910a9e001404085b300060b340aa8011007a1872005c0051cde087470180d10c2e019c25c80e2801300941f64005800a002476480808013001404080091a96040407d800b06c603640028d4b0926) (ReplayFast.packedGroup 3 0x19c16d801f060607fc39485910e163c6423d80e30c2e12e4083400d803a0204002800b00120a6c00b800d0166003e0028056801b14e4003886500ca018c02c819f0232004a004c00b003a001414d8b31010216cc001869707ee12440048459001a0be40078d4b0ab2013c270823d00ca014a007c3f7092211fc17c812506520234701823d023e02b2006c00b000a0204004801d053616cc001849107ee2cc423f800d01a6019c07180cf005e04ea006c3a1065200a2004c4910102002c00e8005053616cc001807100122dac01b844700ce038c00880d3019e188c331846303c1002604083f70922002c00e80050536)) (q (ReplayFast.packedGroup 2 0xc70180051eea3cbc007819505f2003429c8007044e0b840eb805c801b3d8c092865d041e14e417c849302ba06ec0cf805d015a01e468b8cc30242016c68687670745000e0408007001616cc00280030d2e007414d8009002e0be424986d51662352c053800d015e020c027808b0112035c1fc8d45058a) (ReplayFast.packedGroup 1 0x1c2002c002801d0536002400b8003000211840388b671a22197400a8d4a800702040058005003a0a6c00480171662))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23857 : (runProg 6 (evenMask 217) (s23857,get4 s23857 0) p23857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h64 h72 h76 h78 h79 h80 h84 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s23857 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4431,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1173 u24 24),(R (R Z5628 u39 39) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u106 Z2165 106),(R (R Z7501 u24 24) u28 28),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z2983⟩,⟨⟨Z218,(R (R Z4636 u39 39) u103 103),Z218,Z218⟩,⟨Z1396,(R (R Z5746 u96 96) u112 112),Z1396,Z1396⟩,⟨(R u45 Z2331 45),(R (R Z7747 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5861,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2603 113),Z3498⟩,⟨⟨(R u84 Z1022 84),(R (R Z5485 u39 39) u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1854,Z6860,Z1854,Z1854⟩,Z2779,Z3827⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4490,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1228 84),(R Z5662 u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2198,(R (R Z7617 u64 64) u128 128),Z2198,Z2198⟩,Z3005⟩,⟨⟨(R u78 Z291 78),(R Z4694 u112 112),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1471 29),(R Z5774 u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2490 49),(R (R Z7817 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4873 u72 72),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u106 Z1749 106),(R Z6355 u24 24),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2660,Z3591⟩,⟨⟨(R u84 Z1040 84),Z5523,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 Z1906 109),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2822,Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4535 u96 96) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1307,(R (R Z5685 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2239,(R (R (R Z7666 u24 24) u64 64) u128 128),Z2239,Z2239⟩,Z3034⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4726,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1495 93),Z5805,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2521 113),Z3317⟩,⟨⟨Z883,(R Z5426 u112 112),Z883,Z883⟩,⟨(R Z1812 u103 103),(R (R Z6700 u64 64) u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2708 113),Z3644⟩,⟨⟨Z1105,(R (R Z5562 u39 39) u103 103),Z1105,Z1105⟩,⟨Z1962,(R (R (R Z7127 u28 28) u64 64) u128 128),Z1962,Z1962⟩,(R (R Z2866 u24 24) u64 64),(R (R (R Z4020 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4598,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,(R Z5721 u96 96),Z1355,Z1355⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R (R Z7711 u28 28) u64 64) u128 128),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3054⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z4816 u72 72),(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1553,(R (R Z5827 u39 39) u103 103),Z1553,Z1553⟩,(R u113 Z2554 113),Z3384⟩,⟨⟨(R Z958 u20 20),Z5452,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1829,(R Z6821 u24 24),Z1829,Z1829⟩,Z2754,Z3760⟩,⟨⟨Z1139,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1139,Z1139⟩,⟨Z2048,(R (R Z7277 u64 64) u128 128),Z2048,Z2048⟩,(R u113 Z2928 113),(R Z4352 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4440 u39 39) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1179,(R Z5643 u112 112),Z1179,Z1179⟩,⟨(R u106 Z2172 106),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z2987⟩,⟨⟨(R u65 Z232 65),(R (R Z4643 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1408,(R Z5751 u96 96),Z1408,Z1408⟩,⟨(R u45 Z2383 45),Z7769,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u12 Z567 12),(R (R Z4849 u72 72) u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5867 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2614 113),Z3506⟩,⟨⟨(R u84 Z1027 84),(R Z5500 u112 112),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1859,(R (R Z6868 u64 64) u128 128),Z1859,Z1859⟩,Z2783,Z3845⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4506,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1251 u72 72) u96 96),Z5670,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2211,(R (R Z7635 u24 24) u28 28),Z2211,Z2211⟩,Z3011⟩,⟨⟨Z303,(R Z4699 u112 112),Z303,Z303⟩,⟨(R u29 Z1475 29),(R Z5782 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2508 113),Z3211⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R (R (R (R Z4878 u39 39) u72 72) u103 103) u112 112),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u106 Z1753 106),(R Z6484 u24 24),(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2665,Z3615⟩,⟨⟨(R u29 Z1050 29),Z5531,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1937,(R Z6985 u28 28),Z1937,Z1937⟩,Z2835,Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4543 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1329 u28 28),(R Z5698 u112 112),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2247,(R (R (R Z7677 u24 24) u64 64) u128 128),Z2247,Z2247⟩,Z3041⟩,⟨⟨(R u1 Z408 1),(R Z4799 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),(R Z5809 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2525 49),Z3331⟩,⟨⟨(R Z907 u20 20),Z5433,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1817 u103 103),(R Z6720 u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2720 113),Z3675⟩,⟨⟨(R Z1118 u24 24),(R Z5572 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1971 u110 110),(R Z7176 u24 24),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2873,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4606,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1359,(R (R (R Z5726 u39 39) u96 96) u103 103),Z1359,Z1359⟩,⟨(R u45 Z2301 45),(R Z7721 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u78 Z502 78),(R Z4824 u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1564 29),(R (R (R Z5831 u39 39) u103 103) u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2558 113),Z3401⟩,⟨⟨(R u84 Z968 84),(R Z5460 u96 96),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1833,(R Z6837 u28 28),Z1833,Z1833⟩,Z2764,Z3764⟩,⟨⟨Z1144,(R Z5607 u96 96),Z1144,Z1144⟩,⟨Z2068,(R Z7334 u24 24),Z2068,Z2068⟩,Z2946,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4459,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1190,Z5649,Z1190,Z1190⟩,⟨(R u106 Z2182 106),(R (R Z7551 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u106 Z2991 106)⟩,⟨⟨Z247,(R (R Z4648 u39 39) u103 103),Z247,Z247⟩,⟨Z1412,Z5759,Z1412,Z1412⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z7781 u64 64) u128 128),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4857 u72 72) u96 96),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6028 u64 64) u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2628,Z3536⟩,⟨⟨(R u84 Z1032 84),Z5507,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1864,(R Z6890 u28 28),Z1864,Z1864⟩,Z2787,Z3863⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4515 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1261 29),Z5676,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2223,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),Z2223,Z2223⟩,Z3018⟩,⟨⟨(R u79 Z343 79),(R Z4706 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1484 93),(R (R Z5790 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2512 113),(R Z3235 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4882 u39 39) u72 72) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,(R (R (R Z6532 u28 28) u64 64) u128 128),Z1765,Z1765⟩,(R u84 Z2669 84),Z3619⟩,⟨⟨(R u93 Z1070 93),(R Z5539 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,Z7009,Z1946,Z1946⟩,(R Z2839 u103 103),Z3886⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4568,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1337,Z5705,Z1337,Z1337⟩,⟨(R u12 Z2252 12),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3045⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4805 u39 39) u72 72) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1507 29),Z5813,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2530 49),Z3339⟩,⟨⟨(R u84 Z923 84),Z5439,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1821,(R (R Z6747 u64 64) u128 128),Z1821,Z1821⟩,Z2743,Z3719⟩,⟨⟨Z1124,(R Z5579 u112 112),Z1124,Z1124⟩,⟨(R Z1976 u110 110),(R (R Z7214 u64 64) u128 128),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z2887 u128 128),(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4620,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1380,(R (R (R Z5730 u39 39) u96 96) u103 103),Z1380,Z1380⟩,⟨(R u45 Z2312 45),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3082⟩,⟨⟨Z512,(R Z4828 u72 72),Z512,Z512⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z5835 u39 39) u103 103),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u49 Z2577 49),Z3434⟩,⟨⟨Z979,(R Z5468 u112 112),Z979,Z979⟩,⟨Z1837,Z6841,Z1837,Z1837⟩,Z2771,Z3774⟩,⟨⟨Z1148,Z5615,Z1148,Z1148⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z7341 u24 24),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,Z2964,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4469 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1197,(R (R Z5658 u96 96) u112 112),Z1197,Z1197⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7586 u28 28),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3000⟩,⟨⟨(R Z272 u14 14),Z4686,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u84 Z1454 84),(R (R Z5764 u39 39) u103 103),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7802 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4865 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1734 u42 42),(R (R Z6168 u64 64) u128 128),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R Z2652 u20 20),Z3572⟩,⟨⟨(R u84 Z1036 84),(R Z5516 u112 112),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1869,(R Z6960 u28 28),Z1869,Z1869⟩,Z2815,Z3873⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4523 u39 39) u96 96) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1292 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,(R Z7658 u24 24),Z2235,Z2235⟩,Z3030⟩,⟨⟨Z360,Z4714,Z360,Z360⟩,⟨(R u93 Z1489 93),(R (R Z5794 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2516 113),(R Z3258 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4903 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1799,(R (R Z6628 u64 64) u128 128),Z1799,Z1799⟩,(R u84 Z2673 84),Z3637⟩,⟨⟨(R u93 Z1083 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1954,(R Z7110 u24 24),Z1954,Z1954⟩,Z2846,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4588,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1347,(R (R Z5712 u96 96) u112 112),Z1347,Z1347⟩,⟨(R u106 Z2270 106),(R Z7703 u28 28),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3049⟩,⟨⟨(R Z455 u77 77),(R Z4812 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1533 93),(R (R (R Z5823 u39 39) u103 103) u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2550 113),Z3359⟩,⟨⟨Z927,Z5444,Z927,Z927⟩,⟨Z1825,(R Z6768 u28 28),Z1825,Z1825⟩,Z2749,Z3735⟩,⟨⟨Z1131,Z5589,Z1131,Z1131⟩,⟨Z2044,(R Z7240 u28 28),Z2044,Z2044⟩,(R Z2891 u128 128),(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R (R Z4631 u39 39) u103 103) u112 112),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1385 u28 28),(R Z5742 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2322 109),Z7735,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3093⟩,⟨⟨(R Z538 u15 15),(R Z4836 u72 72),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5854 u112 112),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R u49 Z2588 49),Z3491⟩,⟨⟨(R u84 Z1018 84),Z5479,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1848,Z6850,Z1848,Z1848⟩,Z2775,Z3800⟩,⟨⟨(R Z1169 u24 24),Z5621,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R (R Z7352 u28 28) u64 64) u128 128),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z2976,Z4414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4437 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1175,(R (R Z5629 u39 39) u103 103),Z1175,Z1175⟩,⟨(R u106 Z2166 106),(R Z7505 u24 24),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u106 Z2984 106)⟩,⟨⟨(R u65 Z221 65),(R (R Z4638 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1402,(R Z5747 u96 96),Z1402,Z1402⟩,⟨(R u45 Z2332 45),Z7748,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u79 Z556 79),(R Z4846 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5863 u112 112),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,(R u113 Z2604 113),Z3500⟩,⟨⟨(R u84 Z1023 84),(R (R Z5486 u39 39) u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1855,(R (R Z6862 u64 64) u128 128),Z1855,Z1855⟩,Z2780,Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4494 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1231,Z5666,Z1231,Z1231⟩,⟨Z2199,(R (R Z7622 u64 64) u128 128),Z2199,Z2199⟩,Z3006⟩,⟨⟨(R u78 Z293 78),(R Z4695 u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1472 29),Z5776,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2505 49),(R (R Z7832 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R Z4874 u72 72),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨Z1750,(R (R Z6400 u64 64) u128 128),Z1750,Z1750⟩,(R u84 Z2661 84),Z3596⟩,⟨⟨(R u84 Z1041 84),Z5526,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1920 u103 103),(R Z6982 u28 28),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2828,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4536 u96 96) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1316,(R (R Z5686 u39 39) u103 103),Z1316,Z1316⟩,⟨Z2240,(R Z7668 u24 24),Z2240,Z2240⟩,Z3035⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4727,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1497 93),Z5806,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2522,Z3318⟩,⟨⟨(R Z904 u20 20),Z5430,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1813 u103 103),(R (R Z6708 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2713 113),Z3649⟩,⟨⟨Z1114,(R (R Z5563 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1963,Z7145,Z1963,Z1963⟩,Z2867,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4601 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,(R Z5722 u96 96),Z1356,Z1356⟩,⟨(R u45 Z2297 45),(R Z7714 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3055⟩,⟨⟨(R u78 Z491 78),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1554 29),(R (R (R Z5828 u39 39) u103 103) u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2555 113),Z3395⟩,⟨⟨(R Z959 u20 20),(R Z5455 u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1830,(R (R (R Z6828 u24 24) u64 64) u128 128),Z1830,Z1830⟩,Z2757,Z3761⟩,⟨⟨Z1140,(R (R Z5603 u96 96) u112 112),Z1140,Z1140⟩,⟨Z2049,(R Z7308 u24 24),Z2049,Z2049⟩,(R u113 Z2933 113),Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1181,(R Z5645 u112 112),Z1181,Z1181⟩,⟨(R u106 Z2176 106),(R Z7520 u28 28),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u106 Z2988 106)⟩,⟨⟨(R u65 Z233 65),(R (R Z4644 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1409,(R Z5752 u96 96),Z1409,Z1409⟩,⟨(R u45 Z2385 45),Z7770,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u12 Z569 12),(R (R Z4850 u72 72) u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5868 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2615 113),Z3528⟩,⟨⟨(R u84 Z1028 84),(R Z5501 u112 112),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1860,(R (R Z6873 u64 64) u128 128),Z1860,Z1860⟩,Z2784,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4507,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,Z5671,Z1254,Z1254⟩,⟨Z2212,(R (R Z7636 u24 24) u28 28),Z2212,Z2212⟩,Z3012⟩,⟨⟨Z306,(R Z4702 u112 112),Z306,Z306⟩,⟨(R u29 Z1476 29),Z5784,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2509 113),(R Z3232 u64 64)⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R (R Z4879 u39 39) u72 72) u103 103),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u106 Z1755 106),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2666,Z3616⟩,⟨⟨(R u29 Z1051 29),(R Z5533 u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1938,(R Z6986 u28 28),Z1938,Z1938⟩,(R Z2836 u103 103),Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4546 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1330 u28 28),(R Z5699 u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2248,(R Z7679 u24 24),Z2248,Z2248⟩,Z3042⟩,⟨⟨(R u1 Z414 1),(R Z4800 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1502 29),(R Z5810 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2526 49),Z3333⟩,⟨⟨(R u84 Z920 84),Z5434,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1818,(R (R Z6730 u64 64) u128 128),Z1818,Z1818⟩,(R u113 Z2726 113),Z3679⟩,⟨⟨(R Z1119 u24 24),Z5574,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1972 u110 110),(R Z7177 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2876,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4611,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),Z1360,Z1360⟩,⟨(R u45 Z2303 45),(R (R (R Z7722 u28 28) u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z4825 u72 72),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u29 Z1566 29),(R (R Z5832 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2574,Z3412⟩,⟨⟨(R u84 Z969 84),(R Z5461 u96 96),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1834,(R (R (R Z6838 u28 28) u64 64) u128 128),Z1834,Z1834⟩,Z2768,Z3765⟩,⟨⟨Z1145,(R (R Z5609 u39 39) u103 103),Z1145,Z1145⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z7335 u24 24),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,Z2953,(R Z4378 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4462,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1193,(R Z5654 u96 96),Z1193,Z1193⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z7567 u24 24) u28 28),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R u106 Z2992 106)⟩,⟨⟨Z250,(R Z4674 u112 112),Z250,Z250⟩,⟨(R u84 Z1441 84),Z5760,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z7786 u64 64) u128 128),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4858 u72 72) u96 96),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6057 u28 28),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2645,Z3540⟩,⟨⟨(R u84 Z1033 84),Z5508,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1865,(R Z6905 u24 24),Z1865,Z1865⟩,Z2796,Z3864⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4517 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),Z5677,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2224,(R (R (R Z7651 u24 24) u64 64) u128 128),Z2224,Z2224⟩,Z3026⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4707 u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1485 93),(R (R (R Z5791 u39 39) u103 103) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2513 113),Z3237⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4899 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1786 u39 39),(R (R Z6568 u64 64) u128 128),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u84 Z2670 84),Z3620⟩,⟨⟨(R u93 Z1076 93),(R Z5540 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,(R (R Z7015 u64 64) u128 128),Z1948,Z1948⟩,Z2840,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4570 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1341,Z5707,Z1341,Z1341⟩,⟨(R u12 Z2260 12),(R (R (R Z7687 u24 24) u64 64) u128 128),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3046⟩,⟨⟨(R u65 Z446 65),(R Z4809 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1509 29),Z5814,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2531 49),Z3341⟩,⟨⟨(R u84 Z924 84),Z5441,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1822,(R Z6753 u28 28),Z1822,Z1822⟩,Z2744,Z3722⟩,⟨⟨Z1125,(R Z5580 u112 112),Z1125,Z1125⟩,⟨Z2030,(R (R Z7227 u24 24) u28 28),Z2030,Z2030⟩,(R Z2888 u128 128),(R Z4047 u72 72)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4627 u39 39) u103 103),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1382 u28 28),(R (R (R Z5731 u39 39) u96 96) u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2318 109),(R (R (R Z7731 u28 28) u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3086⟩,⟨⟨(R u12 Z516 12),(R Z4829 u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1592 93),(R (R Z5836 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2578 49),Z3437⟩,⟨⟨Z980,(R (R Z5473 u39 39) u103 103),Z980,Z980⟩,⟨Z1838,Z6842,Z1838,Z1838⟩,Z2772,Z3793⟩,⟨⟨Z1160,Z5616,Z1160,Z1160⟩,⟨Z2083,(R (R (R Z7342 u24 24) u64 64) u128 128),Z2083,Z2083⟩,(R Z2970 u42 42),(R Z4402 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4470 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1198,(R Z5659 u96 96),Z1198,Z1198⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R (R Z7587 u28 28) u64 64) u128 128),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3002⟩,⟨⟨(R u78 Z281 78),Z4688,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R Z5765 u39 39) u103 103),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7807 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4866 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1735,(R (R Z6232 u64 64) u128 128),Z1735,Z1735⟩,(R Z2653 u20 20),Z3575⟩,⟨⟨(R u84 Z1037 84),Z5519,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1870,(R Z6974 u24 24),Z1870,Z1870⟩,Z2817,Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4524 u39 39) u96 96) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5682 u39 39) u103 103) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2236,(R (R (R Z7659 u24 24) u64 64) u128 128),Z2236,Z2236⟩,Z3031⟩,⟨⟨Z366,Z4718,Z366,Z366⟩,⟨(R u93 Z1490 93),(R (R Z5795 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2517 113),(R Z3260 u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5418,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1800,(R (R Z6652 u64 64) u128 128),Z1800,Z1800⟩,(R u84 Z2674 84),Z3639⟩,⟨⟨Z1091,(R Z5554 u112 112),Z1091,Z1091⟩,⟨Z1956,(R (R (R Z7117 u24 24) u64 64) u128 128),Z1956,Z1956⟩,Z2852,(R Z4014 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4590 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1349,(R Z5715 u96 96),Z1349,Z1349⟩,⟨(R u106 Z2271 106),(R (R (R Z7704 u28 28) u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3050⟩,⟨⟨Z459,(R Z4813 u72 72),Z459,Z459⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5824 u39 39) u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u113 Z2551 113),Z3370⟩,⟨⟨Z929,(R (R Z5446 u39 39) u103 103),Z929,Z929⟩,⟨Z1826,(R (R Z6805 u64 64) u128 128),Z1826,Z1826⟩,Z2750,Z3756⟩,⟨⟨Z1134,(R (R Z5590 u39 39) u103 103),Z1134,Z1134⟩,⟨Z2045,(R (R (R Z7247 u28 28) u64 64) u128 128),Z2045,Z2045⟩,(R Z2892 u128 128),(R (R Z4338 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z4632 u39 39) u103 103) u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1390,(R (R Z5743 u96 96) u112 112),Z1390,Z1390⟩,⟨(R u109 Z2323 109),(R (R Z7740 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3094⟩,⟨⟨(R u79 Z550 79),(R Z4837 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5855 u112 112),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,(R u49 Z2589 49),Z3493⟩,⟨⟨(R u84 Z1019 84),(R (R Z5482 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1849,(R (R Z6855 u64 64) u128 128),Z1849,Z1849⟩,Z2776,Z3813⟩,⟨⟨(R Z1170 u24 24),Z5622,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7376 u64 64) u128 128),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u106 Z2978 106),Z4418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4438 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1177,(R (R Z5630 u39 39) u103 103),Z1177,Z1177⟩,⟨(R u106 Z2170 106),(R Z7507 u24 24),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z2985⟩,⟨⟨(R u65 Z226 65),(R (R Z4639 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1406,(R Z5748 u96 96),Z1406,Z1406⟩,⟨(R u45 Z2337 45),(R (R Z7753 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3102⟩,⟨⟨(R u79 Z557 79),(R Z4847 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5864 u112 112),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,(R u113 Z2612 113),Z3503⟩,⟨⟨(R u84 Z1025 84),(R (R Z5487 u39 39) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1856,Z6863,Z1856,Z1856⟩,Z2781,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4496 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1234 84),(R Z5667 u112 112),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2209,(R (R Z7633 u24 24) u28 28),Z2209,Z2209⟩,Z3008⟩,⟨⟨(R Z296 u72 72),(R Z4696 u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1473 29),(R Z5779 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2506 113),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4875 u72 72),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1751,(R (R Z6448 u64 64) u128 128),Z1751,Z1751⟩,(R u84 Z2663 84),Z3613⟩,⟨⟨Z1042,(R Z5527 u112 112),Z1042,Z1042⟩,⟨Z1924,(R Z6983 u28 28),Z1924,Z1924⟩,Z2831,Z3879⟩⟩,⟨⟨⟨Z88,(R Z4538 u96 96),Z88,Z88⟩,⟨Z1327,(R Z5693 u112 112),Z1327,Z1327⟩,⟨Z2241,(R Z7671 u24 24),Z2241,Z2241⟩,Z3037⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4730,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5807 u112 112),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u49 Z2523 49),Z3327⟩,⟨⟨(R Z905 u20 20),Z5431,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1814 u103 103),(R (R Z6712 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2714 113),Z3651⟩,⟨⟨(R Z1116 u24 24),(R (R Z5564 u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1966,(R (R Z7151 u64 64) u128 128),Z1966,Z1966⟩,Z2869,(R (R Z4030 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4602 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,(R Z5723 u96 96),Z1357,Z1357⟩,⟨(R u45 Z2298 45),(R Z7716 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3060⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4822 u72 72),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u29 Z1555 29),(R (R (R Z5829 u39 39) u103 103) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2556 113),Z3397⟩,⟨⟨(R Z960 u20 20),(R (R (R Z5456 u39 39) u96 96) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1831,(R Z6831 u28 28),Z1831,Z1831⟩,Z2762,Z3762⟩,⟨⟨Z1142,(R Z5605 u96 96),Z1142,Z1142⟩,⟨Z2050,Z7313,Z2050,Z2050⟩,(R u113 Z2934 113),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4450 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1184,Z5647,Z1184,Z1184⟩,⟨(R u106 Z2177 106),(R (R (R Z7521 u28 28) u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u106 Z2989 106)⟩,⟨⟨(R u65 Z239 65),(R (R Z4646 u39 39) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1410,(R (R Z5753 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u45 Z2394 45),(R (R Z7775 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u12 Z574 12),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5872,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2616 113),Z3531⟩,⟨⟨(R u84 Z1029 84),(R Z5502 u112 112),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1862,(R (R Z6877 u64 64) u128 128),Z1862,Z1862⟩,Z2785,Z3860⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4510,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),(R (R Z5672 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2214,(R (R Z7637 u24 24) u28 28),Z2214,Z2214⟩,Z3016⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R Z4703 u112 112),(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨(R u29 Z1477 29),Z5787,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2510 113),(R Z3233 u64 64)⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R (R (R Z4880 u39 39) u72 72) u103 103),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u106 Z1756 106),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u84 Z2667 84),Z3617⟩,⟨⟨(R u29 Z1056 29),(R (R (R Z5534 u39 39) u96 96) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1940,(R Z6988 u28 28),Z1940,Z1940⟩,(R Z2837 u103 103),Z3883⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4550 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1333 u28 28),(R Z5700 u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u12 Z2249 12),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3043⟩,⟨⟨Z429,(R Z4801 u72 72),Z429,Z429⟩,⟨(R u29 Z1504 29),Z5811,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2527 49),Z3335⟩,⟨⟨(R u84 Z921 84),(R (R Z5435 u39 39) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1819,(R Z6736 u24 24),Z1819,Z1819⟩,Z2731,Z3691⟩,⟨⟨(R Z1121 u24 24),Z5576,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1974 u110 110),Z7181,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2879,(R Z4039 u72 72)⟩⟩,⟨⟨⟨Z139,Z4618,Z139,Z139⟩,⟨Z1374,(R (R (R Z5728 u39 39) u96 96) u103 103),Z1374,Z1374⟩,⟨(R u45 Z2305 45),(R (R (R Z7726 u28 28) u64 64) u128 128),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4826 u72 72),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u29 Z1568 29),(R (R Z5833 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2575,Z3417⟩,⟨⟨(R u84 Z970 84),(R Z5462 u96 96),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1835,Z6839,Z1835,Z1835⟩,Z2769,Z3767⟩,⟨⟨Z1146,(R Z5612 u112 112),Z1146,Z1146⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z7336 u24 24),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,Z2957,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4464,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1195,(R (R (R Z5655 u39 39) u96 96) u103 103),Z1195,Z1195⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R (R Z7577 u24 24) u64 64) u128 128),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z2994⟩,⟨⟨Z259,Z4678,Z259,Z259⟩,⟨Z1443,(R (R Z5762 u39 39) u103 103),Z1443,Z1443⟩,⟨(R Z2456 u64 64),Z7797,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4859 u72 72),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6059 u28 28),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2650 u20 20),Z3564⟩,⟨⟨(R u84 Z1034 84),(R Z5510 u96 96),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1867,(R Z6921 u28 28),Z1867,Z1867⟩,Z2802,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4521 u39 39) u96 96) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1286 93),Z5678,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2225,(R Z7652 u24 24),Z2225,Z2225⟩,Z3028⟩,⟨⟨Z354,Z4710,Z354,Z354⟩,⟨(R u93 Z1486 93),(R (R Z5792 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2514 113),Z3254⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4901 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1788 u39 39),(R (R Z6600 u64 64) u128 128),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2671,Z3632⟩,⟨⟨(R u93 Z1077 93),(R Z5541 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1951,(R (R Z7106 u64 64) u128 128),Z1951,Z1951⟩,Z2841,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4572 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1343,(R Z5708 u96 96),Z1343,Z1343⟩,⟨(R u12 Z2261 12),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3047⟩,⟨⟨(R u65 Z447 65),(R Z4810 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1531 93),Z5815,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2532 49),Z3351⟩,⟨⟨(R u84 Z925 84),Z5442,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1823,Z6756,Z1823,Z1823⟩,Z2746,Z3724⟩,⟨⟨Z1127,Z5583,Z1127,Z1127⟩,⟨Z2041,(R Z7233 u24 24),Z2041,Z2041⟩,Z2889,Z4314⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R (R Z4629 u39 39) u103 103) u112 112),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1383 u28 28),(R (R Z5738 u96 96) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2319 109),(R (R (R Z7732 u28 28) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3087⟩,⟨⟨(R u12 Z520 12),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5837 u39 39) u103 103),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u49 Z2579 49),Z3488⟩,⟨⟨Z982,(R Z5476 u112 112),Z982,Z982⟩,⟨Z1845,(R (R Z6847 u64 64) u128 128),Z1845,Z1845⟩,Z2773,Z3794⟩,⟨⟨Z1161,(R (R Z5617 u39 39) u103 103),Z1161,Z1161⟩,⟨(R u45 Z2096 45),(R Z7345 u28 28),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2973,Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4478,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1199,(R Z5660 u96 96),Z1199,Z1199⟩,⟨Z2189,(R (R Z7596 u64 64) u128 128),Z2189,Z2189⟩,Z3003⟩,⟨⟨(R u78 Z282 78),Z4692,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1468 29),(R (R Z5766 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7811 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4867 u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R Z1736 u42 42),(R (R Z6292 u64 64) u128 128),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R Z2654 u20 20),Z3578⟩,⟨⟨(R u84 Z1038 84),(R Z5521 u96 96),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1871,(R Z6975 u24 24),Z1871,Z1871⟩,Z2818,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4530 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1299 93),(R (R Z5683 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2237,(R Z7660 u24 24),Z2237,Z2237⟩,Z3032⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4719,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1492 93),(R Z5802 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2518 113),(R Z3261 u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5419,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1801,(R (R Z6672 u64 64) u128 128),Z1801,Z1801⟩,Z2675,Z3641⟩,⟨⟨Z1095,(R (R Z5560 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1957,(R Z7120 u28 28),Z1957,Z1957⟩,(R (R Z2864 u24 24) u64 64),(R (R (R Z4018 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4591 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1350,(R (R (R Z5717 u39 39) u96 96) u103 103),Z1350,Z1350⟩,⟨Z2276,(R Z7707 u28 28),Z2276,Z2276⟩,Z3051⟩,⟨⟨(R u12 Z462 12),(R Z4814 u72 72),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1535 93),(R (R Z5825 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2552 113),Z3375⟩,⟨⟨Z934,(R Z5449 u112 112),Z934,Z934⟩,⟨Z1827,(R (R Z6817 u64 64) u128 128),Z1827,Z1827⟩,Z2752,Z3758⟩,⟨⟨Z1135,Z5596,Z1135,Z1135⟩,⟨Z2046,(R (R Z7256 u64 64) u128 128),Z2046,Z2046⟩,(R u49 Z2895 49),Z4346⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4634 u39 39) u103 103),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1393,(R (R Z5744 u96 96) u112 112),Z1393,Z1393⟩,⟨(R u109 Z2325 109),Z7741,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3098⟩,⟨⟨(R u79 Z551 79),(R (R Z4838 u72 72) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5856 u112 112),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,(R u49 Z2590 49),Z3495⟩,⟨⟨(R u84 Z1020 84),(R (R (R Z5483 u39 39) u103 103) u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1851,Z6856,Z1851,Z1851⟩,Z2777,Z3823⟩,⟨⟨(R Z1171 u24 24),Z5623,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2121 109),Z7380,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2979,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4439 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1178,(R (R Z5631 u39 39) u103 103),Z1178,Z1178⟩,⟨(R u106 Z2171 106),(R Z7509 u24 24),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u106 Z2986 106)⟩,⟨⟨(R u65 Z227 65),(R (R Z4642 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1407,(R Z5750 u96 96),Z1407,Z1407⟩,⟨Z2382,(R (R Z7758 u64 64) u128 128),Z2382,Z2382⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z562 u76 76),(R Z4848 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5865 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2613 113),Z3505⟩,⟨⟨(R u84 Z1026 84),(R Z5499 u112 112),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1857,Z6864,Z1857,Z1857⟩,Z2782,Z3842⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4498,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1240 84),Z5668,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2210,(R (R Z7634 u24 24) u28 28),Z2210,Z2210⟩,Z3009⟩,⟨⟨Z300,(R Z4698 u112 112),Z300,Z300⟩,⟨(R u29 Z1474 29),(R Z5780 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2507 113),(R Z3209 u110 110)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u106 Z1752 106),(R (R Z6449 u24 24) u28 28),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u84 Z2664 84),Z3614⟩,⟨⟨(R u29 Z1044 29),Z5529,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,(R Z6984 u28 28),Z1936,Z1936⟩,(R Z2834 u103 103),Z3880⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4542 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1328 u28 28),Z5695,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2242,(R (R (R Z7672 u24 24) u64 64) u128 128),Z2242,Z2242⟩,Z3038⟩,⟨⟨Z406,Z4732,Z406,Z406⟩,⟨Z1500,(R Z5808 u112 112),Z1500,Z1500⟩,(R u49 Z2524 49),Z3328⟩,⟨⟨(R Z906 u20 20),(R Z5432 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1815,(R Z6719 u24 24),Z1815,Z1815⟩,(R u113 Z2719 113),Z3672⟩,⟨⟨(R Z1117 u24 24),(R (R Z5565 u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1969,(R (R Z7157 u64 64) u128 128),Z1969,Z1969⟩,Z2870,(R (R Z4031 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4604 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1358,(R Z5724 u96 96),Z1358,Z1358⟩,⟨(R u45 Z2300 45),(R (R (R Z7717 u28 28) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3066⟩,⟨⟨(R u106 Z495 106),(R Z4823 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1557 29),(R (R (R Z5830 u39 39) u103 103) u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2557 113),Z3399⟩,⟨⟨(R u84 Z967 84),(R (R Z5459 u96 96) u112 112),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1832,(R Z6832 u28 28),Z1832,Z1832⟩,Z2763,Z3763⟩,⟨⟨Z1143,(R Z5606 u96 96),Z1143,Z1143⟩,⟨(R Z2053 u39 39),(R (R Z7332 u24 24) u28 28),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2942,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4451 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1187,Z5648,Z1187,Z1187⟩,⟨(R u106 Z2178 106),(R (R Z7545 u64 64) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z2990⟩,⟨⟨(R Z244 u77 77),(R (R Z4647 u39 39) u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1411,(R Z5756 u112 112),Z1411,Z1411⟩,⟨(R u109 Z2420 109),Z7777,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u12 Z580 12),(R (R Z4856 u72 72) u96 96),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6025 u64 64) u128 128),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2617 113),Z3534⟩,⟨⟨(R u84 Z1030 84),Z5506,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1863,(R Z6889 u24 24),Z1863,Z1863⟩,Z2786,Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4512,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1260 29),(R Z5675 u112 112),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2218,(R (R Z7641 u24 24) u28 28),Z2218,Z2218⟩,Z3017⟩,⟨⟨(R u79 Z340 79),(R Z4704 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1483 29),Z5788,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2511 113),(R Z3234 u64 64)⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R (R Z4881 u39 39) u72 72) u103 103),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1761,(R (R (R Z6529 u28 28) u64 64) u128 128),Z1761,Z1761⟩,Z2668,Z3618⟩,⟨⟨(R u29 Z1057 29),(R (R Z5537 u96 96) u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1943,(R (R (R Z6991 u28 28) u64 64) u128 128),Z1943,Z1943⟩,(R Z2838 u103 103),Z3885⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4559 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1335,(R Z5701 u112 112),Z1335,Z1335⟩,⟨(R u12 Z2251 12),(R (R (R Z7684 u24 24) u64 64) u128 128),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3044⟩,⟨⟨(R u65 Z434 65),(R (R Z4802 u72 72) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1505 29),Z5812,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2529 49),Z3337⟩,⟨⟨(R u84 Z922 84),(R Z5438 u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1820,(R Z6737 u28 28),Z1820,Z1820⟩,Z2734,Z3716⟩,⟨⟨Z1122,(R Z5577 u112 112),Z1122,Z1122⟩,⟨(R Z1975 u110 110),(R Z7203 u24 24),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2882,(R Z4042 u72 72)⟩⟩,⟨⟨⟨Z141,Z4619,Z141,Z141⟩,⟨Z1375,(R (R (R Z5729 u39 39) u96 96) u103 103),Z1375,Z1375⟩,⟨(R u45 Z2306 45),(R Z7728 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3080⟩,⟨⟨(R u106 Z505 106),(R (R Z4827 u72 72) u96 96),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1590 93),(R (R Z5834 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2576 49),Z3427⟩,⟨⟨(R u84 Z971 84),(R Z5463 u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1836,Z6840,Z1836,Z1836⟩,Z2770,Z3769⟩,⟨⟨Z1147,Z5613,Z1147,Z1147⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z7340 u24 24),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,Z2959,(R (R Z4390 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4466,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1196,(R Z5657 u96 96),Z1196,Z1196⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z7581 u28 28),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z2999⟩,⟨⟨Z263,Z4684,Z263,Z263⟩,⟨(R u84 Z1448 84),(R (R (R Z5763 u39 39) u103 103) u112 112),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2457 u16 16),Z7801,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3158⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R Z4860 u39 39) u72 72) u103 103),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R Z1733 u42 42),(R (R Z6100 u64 64) u128 128),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R Z2651 u20 20),Z3566⟩,⟨⟨(R u84 Z1035 84),(R (R Z5513 u39 39) u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1868,(R Z6947 u24 24),Z1868,Z1868⟩,Z2805,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4522 u39 39) u96 96) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1287 93),Z5679,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2231,(R Z7653 u24 24),Z2231,Z2231⟩,Z3029⟩,⟨⟨Z357,Z4711,Z357,Z357⟩,⟨(R u93 Z1488 93),(R (R Z5793 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2515 113),Z3255⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4902 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,(R (R Z6625 u64 64) u128 128),Z1789,Z1789⟩,(R u84 Z2672 84),Z3633⟩,⟨⟨(R u93 Z1082 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1953,(R (R Z7107 u24 24) u28 28),Z1953,Z1953⟩,Z2843,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4578,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1346,(R (R (R Z5709 u39 39) u96 96) u103 103),Z1346,Z1346⟩,⟨(R u12 Z2262 12),(R Z7698 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3048⟩,⟨⟨(R u65 Z452 65),(R Z4811 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5816,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u113 Z2549 113),Z3352⟩,⟨⟨Z926,(R Z5443 u96 96),Z926,Z926⟩,⟨Z1824,(R (R Z6763 u64 64) u128 128),Z1824,Z1824⟩,Z2748,Z3733⟩,⟨⟨Z1128,Z5584,Z1128,Z1128⟩,⟨Z2043,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2043,Z2043⟩,(R Z2890 u128 128),Z4322⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4630 u39 39) u103 103) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1384 u28 28),(R Z5740 u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2320 109),Z7733,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3088⟩,⟨⟨(R u12 Z522 12),(R Z4834 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1594 93),(R Z5853 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2587 49),Z3489⟩,⟨⟨Z988,Z5478,Z988,Z988⟩,⟨Z1847,Z6848,Z1847,Z1847⟩,Z2774,Z3799⟩,⟨⟨Z1167,(R Z5620 u112 112),Z1167,Z1167⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z7346 u28 28),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u106 Z2975 106),Z4410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4483 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1200,(R Z5661 u96 96),Z1200,Z1200⟩,⟨Z2197,(R (R Z7611 u64 64) u128 128),Z2197,Z2197⟩,Z3004⟩,⟨⟨(R u78 Z290 78),(R Z4693 u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1470 29),(R (R Z5767 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7814 u64 64) u128 128),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3202⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R (R Z4868 u39 39) u72 72) u103 103),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R Z1737 u42 42),(R Z6353 u24 24),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2659,Z3589⟩,⟨⟨(R u84 Z1039 84),Z5522,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1905 109),(R Z6979 u24 24),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2820,Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4534 u96 96) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1304,(R (R Z5684 u39 39) u103 103),Z1304,Z1304⟩,⟨Z2238,(R Z7662 u24 24),Z2238,Z2238⟩,Z3033⟩,⟨⟨(R Z375 u16 16),Z4722,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1493 93),Z5804,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2519 113),Z3263⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5423 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1811,(R (R Z6688 u64 64) u128 128),Z1811,Z1811⟩,(R u49 Z2682 49),Z3642⟩,⟨⟨Z1102,(R (R (R Z5561 u39 39) u103 103) u112 112),Z1102,Z1102⟩,⟨Z1960,(R Z7121 u28 28),Z1960,Z1960⟩,(R (R Z2865 u24 24) u64 64),(R (R (R Z4019 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4592 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1354,(R (R Z5720 u96 96) u112 112),Z1354,Z1354⟩,⟨(R u106 Z2282 106),(R Z7710 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3052⟩,⟨⟨(R u12 Z473 12),(R (R Z4815 u72 72) u96 96),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5826 u39 39) u103 103),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,(R u113 Z2553 113),Z3378⟩,⟨⟨Z936,Z5451,Z936,Z936⟩,⟨Z1828,(R (R Z6818 u24 24) u28 28),Z1828,Z1828⟩,Z2753,Z3759⟩,⟨⟨Z1137,(R Z5599 u96 96),Z1137,Z1137⟩,⟨Z2047,(R (R Z7271 u64 64) u128 128),Z2047,Z2047⟩,(R u113 Z2921 113),(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4635 u39 39) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1395,(R (R Z5745 u96 96) u112 112),Z1395,Z1395⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z7742,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,(R Z3099 u128 128)⟩,⟨⟨Z554,(R Z4840 u72 72),Z554,Z554⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5857,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u49 Z2591 49),Z3496⟩,⟨⟨(R u84 Z1021 84),(R (R Z5484 u39 39) u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1852,Z6857,Z1852,Z1852⟩,Z2778,Z3826⟩,⟨⟨(R Z1172 u24 24),(R (R (R Z5627 u39 39) u103 103) u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2122 109),(R (R Z7382 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u106 Z2982 106),(R Z4426 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23857 ok23857)
